import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
/-!
# Independent realizations and finite packet tests

A local raw function lives in independent ordinary and free coordinates.
Path evaluation records local representatives of that same function; its
independent jets are taken before the path is substituted. A finite request
has its own ordinary slack, controls and numerical rate thresholds.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A derivative slot retains the real or imaginary direction of one complex
independent coordinate. -/
abbrev ComplexDerivativeSlot (n : ℕ) := Fin n × Bool

def complexIndependentJet {n : ℕ} (word : List (ComplexDerivativeSlot n))
    (f : ComplexSpace n → ℂ) : ComplexSpace n → ℂ :=
  match word with
  | [] => f
  | (j, imaginary) :: rest => fun x =>
      fderiv ℝ (complexIndependentJet rest f) x
        (Pi.single j (if imaginary then Complex.I else 1))

/-- The anti-Cauchy–Riemann operator in an actual independent input. -/
def inputDefect {n : ℕ} (j : Fin n) (f : ComplexSpace n → ℂ) : ComplexSpace n → ℂ :=
  fun x => complexIndependentJet [(j, true)] f x -
    Complex.I * complexIndependentJet [(j, false)] f x

/-- Local representatives of a lifted function. Only representatives with the
same retained determination are identified on overlaps.
Source: 04-calculus.tex:90–100,239–241. -/
structure LiftedFunction (Tag : Type) (n : ℕ) where
  Representative : Type
  tag : Representative → Tag
  domain : Representative → Set (ComplexSpace n)
  domain_open : ∀ r, IsOpen (domain r)
  value : Representative → ComplexSpace n → ℂ
  /-- All finite independent derivative orders exist on the original open room.
  Source: 04-calculus.tex:90–109,115–127; 06-additive.tex:1436–1446;
  08-mixed.tex:1215–1219. -/
  smooth : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (value r) (domain r)
  overlap : ∀ r s, tag r = tag s → Set.EqOn (value r) (value s) (domain r ∩ domain s)

/-- A raw realization has no dependence on discarded free coordinates.
This compares points in one local representative, with all ordinary inputs
fixed. Source: 04-calculus.tex:95–100. -/
def LiftedFunction.IndependentBefore {Tag : Type} {n k : ℕ}
    (g : LiftedFunction Tag (n + k)) (node : Fin k → ℕ) (depth : ℕ) : Prop :=
  ∀ r x y, x ∈ g.domain r → y ∈ g.domain r →
    (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
    (∀ j : Fin k, depth ≤ node j →
      x (Fin.natAdd n j) = y (Fin.natAdd n j)) → g.value r x = g.value r y

/-- Local evaluation of every requested independent jet of a lifted raw
function. The formula is an actual representative near each path point.
It is not a derivative of the one-dimensional path parameterization. -/
structure LiftedEvaluation {Tag : Type} {n : ℕ} (g : LiftedFunction Tag n)
    (D : Set ℂ) (input : ℂ → ComplexSpace n) where
  lift : Tag
  jet : List (ComplexDerivativeSlot n) → ℂ → ℂ
  locally_represented : ∀ z ∈ D, ∃ (W : Set ℂ) (r : g.Representative),
    IsOpen W ∧ z ∈ W ∧ g.tag r = lift ∧
      ∀ w ∈ W ∩ D, input w ∈ g.domain r ∧
        ∀ word, jet word w = complexIndependentJet word (g.value r) (input w)

/-- Nested bounded convex complex ordinary boxes with a fixed positive slack.
Source: 04-calculus.tex:46–77. -/
structure OrdinaryRoom (n : ℕ) (b : Space n) where
  smaller : Set (ComplexSpace n)
  larger : Set (ComplexSpace n)
  smaller_open : IsOpen smaller
  larger_open : IsOpen larger
  smaller_convex : Convex ℝ smaller
  larger_convex : Convex ℝ larger
  contains_germ : (fun j => (b j : ℂ)) ∈ smaller
  compact_closure : IsCompact (closure smaller)
  /-- The larger ordinary box is bounded as well.
  Source: 04-calculus.tex:46–50. -/
  larger_compact_closure : IsCompact (closure larger)
  closure_inside : closure smaller ⊆ larger
  slack : ℝ
  slack_positive : 0 < slack
  slack_ball : ∀ x ∈ closure smaller, Metric.ball x slack ⊆ larger

/-- A requested normalization starts at its owning level. Earlier extracted
rates belong to a different coupled band formula. -/
structure NormalizationRequest (m : ℕ) where
  band : Fin m
  exponent : Space m
  no_earlier : ∀ i, i < band → exponent i = 0

/-- A transition has one current level and one fixed prefix. -/
structure TransitionRequest (m : ℕ) where
  sign : Bool
  band : Fin m
  prefixValues : Space band.val
  budget : ℝ

/-- A finite use can require a child on its parent's owning fringe. -/
inductive PacketRegion where
  | band
  | collar
  | fringe
  deriving DecidableEq

structure PacketDomainUse (m : ℕ) where
  sign : Bool
  label : PacketLabel m
  backgroundNode : Option (Fin m)
  owner : Fin m
  region : PacketRegion

/-- A finite set of derivative words that contains, with each word, all of
its subwords: a finite request asks for all derivatives up to a fixed order,
so the Leibniz and chain rules of derived expressions only use requested
words. Source: 04-calculus.tex:101–109. -/
def SublistClosed {α : Type} (D : Finset (List α)) : Prop :=
  ∀ w ∈ D, ∀ v : List α, v.Sublist w → v ∈ D

theorem SublistClosed.empty {α : Type} : SublistClosed (∅ : Finset (List α)) := by
  intro w hw
  simp at hw

theorem SublistClosed.union {α : Type} [DecidableEq α] {D E : Finset (List α)}
    (hD : SublistClosed D) (hE : SublistClosed E) : SublistClosed (D ∪ E) := by
  intro w hw v hv
  rcases Finset.mem_union.mp hw with h | h
  · exact Finset.mem_union_left _ (hD w h v hv)
  · exact Finset.mem_union_right _ (hE w h v hv)

/-- Words read letter by letter through a map stay closed under subwords. -/
theorem SublistClosed.map_letters {α β : Type} {D : Finset (List α)} (hD : SublistClosed D)
    (f : α → β) (hf : Function.Injective (List.map f)) :
    SublistClosed (D.map ⟨List.map f, hf⟩) := by
  intro w hw v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨u', hu', rfl⟩ := List.sublist_map_iff.mp hv
  exact Finset.mem_map.mpr ⟨u', hD u hu u' hu', rfl⟩

/-- Preimages of closed word sets under a letter map are closed. -/
theorem SublistClosed.preimage_letters {α β : Type} {D : Finset (List β)} (hD : SublistClosed D)
    (f : α → β) (hf : Set.InjOn (List.map f) (List.map f ⁻¹' (D : Set (List β)))) :
    SublistClosed (D.preimage (List.map f) hf) := by
  intro w hw v hv
  rw [Finset.mem_preimage] at hw ⊢
  exact hD _ hw _ (hv.map f)

/-- All subwords of a finite set of words form a closed set. -/
theorem SublistClosed.biUnion_sublists {α : Type} [DecidableEq α] (D : Finset (List α)) :
    SublistClosed (D.biUnion fun w => w.sublists.toFinset) := by
  intro w hw v hv
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_sublists] at hw ⊢
  obtain ⟨u, hu, hwu⟩ := hw
  exact ⟨u, hu, hv.trans hwu⟩

/-- Every item is finite. Later requests can retain old labels and joins,
add later normalizations, shrink the ordinary box and move starts. The
derivative words are closed under subwords.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–109. -/
structure PacketRequest (m n k : ℕ) (b : Space n) where
  labels : Finset (Bool × PacketLabel m)
  retainedJoins : Finset (Fin m)
  domainUses : List (PacketDomainUse m)
  minimumSideWeight : ℝ
  minimumSideWeight_positive : 0 < minimumSideWeight
  maximumJoinEpsilon : Fin m → ℝ
  maximumJoinEpsilon_positive : ∀ j, 0 < maximumJoinEpsilon j
  derivatives : Finset (List (ComplexDerivativeSlot (n + k)))
  derivatives_sublist : SublistClosed derivatives
  transitions : List (TransitionRequest m)
  normalizations : Finset (NormalizationRequest m)
  jetOrder : ℕ
  taylorOrder : ℕ
  backstep : ℝ
  /-- The prescribed backstep is positive, so each working anchor lies inside its rooms.
  Source: 02-flags.tex:288–291; 04-calculus.tex:40–43. -/
  backstep_positive : 0 < backstep
  angularBufferPowers : List ℕ
  safeIntervalLength : ℝ
  safeIntervalLength_positive : 0 < safeIntervalLength
  collarWindowConstant : ℝ
  collarWindowConstant_positive : 0 < collarWindowConstant
  ordinary : OrdinaryRoom n b
  /-- Ordinary coefficient domains that a preparation of this request evaluates on (the
  polynomial preparation's recursive terminal leaves); a later request's room must fit the new
  ones (`OrdinaryRoomFits`). A request built from scratch has none.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,280–304. -/
  ordinaryDomainRequirements : List (Set (ComplexSpace n)) := []

/-- The prescribed backstep is nonnegative. -/
theorem PacketRequest.backstep_nonnegative {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : 0 ≤ R.backstep :=
  R.backstep_positive.le

/-- Enlargement of one finite request; ordinary rooms may shrink, and the ordinary domain
requirements are kept (a later request keeps every domain its preparations evaluate on).
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
def PacketRequest.Refines {m n k : ℕ} {b : Space n}
    (A B : PacketRequest m n k b) : Prop :=
  A.labels ⊆ B.labels ∧ A.retainedJoins ⊆ B.retainedJoins ∧ A.derivatives ⊆ B.derivatives ∧
    (∀ u ∈ A.domainUses, u ∈ B.domainUses) ∧
    A.minimumSideWeight ≤ B.minimumSideWeight ∧
    (∀ j, B.maximumJoinEpsilon j ≤ A.maximumJoinEpsilon j) ∧
    (∀ t ∈ A.transitions, t ∈ B.transitions) ∧
    A.normalizations ⊆ B.normalizations ∧ A.jetOrder ≤ B.jetOrder ∧
    A.taylorOrder ≤ B.taylorOrder ∧ A.backstep ≤ B.backstep ∧
    B.ordinary.smaller ⊆ A.ordinary.smaller ∧ B.ordinary.larger ⊆ A.ordinary.larger ∧
    (∀ U ∈ A.ordinaryDomainRequirements, U ∈ B.ordinaryDomainRequirements)

/-- Sufficiently high finite controls are chosen before a controlled family.
This allows locating thin sides without assuming low Taylor orders suffice. -/
structure PacketPlan {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b) where
  working : PacketRequest m n k b
  refines : R.Refines working

/-- Rate and gap tests are explicit finite expressions in current path data.
`sinceAnchor` is the time since the path's anchor, for every number of scales
(the smallest node is measured from a far anchor also with one scale); families
chosen by the packet never list it. It serves thresholds of the form "beyond the
anchor plus a fixed allowance" on later families. With one scale every
expression without it is a function of the time past the path start alone.
Source: 02-flags.tex:288–291,316–321; 03-separation.tex:91–105,1380–1392. -/
inductive RateExpression (m : ℕ) where
  | constant (c : ℝ)
  | logarithm (j : Fin m)
  | scale (j : Fin m)
  | speed (j : Fin m)
  | add (a b : RateExpression m)
  | mul (a b : RateExpression m)
  | inv (a : RateExpression m)
  | exp (a : RateExpression m)
  | log (a : RateExpression m)
  | sinceAnchor

namespace RateExpression

def eval {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) :
    RateExpression m → ℝ → ℝ
  | .constant c => fun _ => c
  | .logarithm j => P.referenceLog j
  | .scale j => P.scale j
  | .speed j => P.rate j
  | .add a b => fun u => eval P a u + eval P b u
  | .mul a b => fun u => eval P a u * eval P b u
  | .inv a => fun u => (eval P a u)⁻¹
  | .exp a => fun u => Real.exp (eval P a u)
  | .log a => fun u => Real.log (eval P a u)
  | .sinceAnchor => fun u => u - P.anchor

/-- An expression that does not use the anchor clock `sinceAnchor`. -/
def ClockFree {m : ℕ} : RateExpression m → Prop
  | .constant _ => True
  | .logarithm _ => True
  | .scale _ => True
  | .speed _ => True
  | .add a b => ClockFree a ∧ ClockFree b
  | .mul a b => ClockFree a ∧ ClockFree b
  | .inv a => ClockFree a
  | .exp a => ClockFree a
  | .log a => ClockFree a
  | .sinceAnchor => False

end RateExpression

/-- Common numerical thresholds; no common return time to smaller boxes is
imposed. Each named comparison tends to infinity on each family member. -/
structure RateThreshold (m : ℕ) where
  comparisons : List (RateExpression m × ℝ)

def RateThreshold.Ready {m k : ℕ} {F : FlagSignature m k}
    (H : RateThreshold m) (P : FreePath F) (u : ℝ) : Prop :=
  ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval P u

/-- A rate expression reads a path only through its reference logarithms and its anchor.
Source: 02-flags.tex:288–291,316–321; 03-separation.tex:91–105. -/
theorem RateExpression.eval_congr {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    (hlog : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor) :
    ∀ (e : RateExpression m) (u : ℝ), e.eval P u = e.eval Q u := by
  intro e
  induction e with
  | constant c => intro u; rfl
  | logarithm j => intro u; simp only [RateExpression.eval]; exact congrFun (congrFun hlog j) u
  | scale j =>
      intro u
      simp only [RateExpression.eval, FreePath.scale]
      rw [congrFun hlog j]
  | speed j =>
      intro u
      simp only [RateExpression.eval, FreePath.rate]
      rw [congrFun hlog j]
  | sinceAnchor =>
      intro u
      simp only [RateExpression.eval]
      rw [hanchor]
  | add a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | mul a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | inv a ha => intro u; simp only [RateExpression.eval, ha u]
  | exp a ha => intro u; simp only [RateExpression.eval, ha u]
  | log a ha => intro u; simp only [RateExpression.eval, ha u]

/-- Readiness passes between paths with the same reference logarithms and anchor.
See 03-separation.tex:91–112 and 04-calculus.tex:66–70. -/
theorem RateThreshold.ready_congr {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    (hlog : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    {H : RateThreshold m} {u : ℝ} (h : H.Ready P u) : H.Ready Q u := by
  intro e he
  rw [← RateExpression.eval_congr hlog hanchor e.1 u]
  exact h e he

/-- No comparison of the threshold uses the anchor clock. -/
def RateThreshold.ClockFree {m : ℕ} (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, e.1.ClockFree

/-- One independent ordinary test on a fixed free path, with its lifted
angular determinations. Source: 03-separation.tex:78–89. -/
structure PacketTest {m k : ℕ} (F : FlagSignature m k) (n : ℕ)
    (b : Space n) (R : PacketRequest m n k b) where
  path : FreePath F
  ordinary : OrdinaryTest n b R.jetOrder
  workingAnchor : ℝ
  working_anchor_after_tuning : path.anchor ≤ workingAnchor
  geometry : AngularGeometry path
  geometry_order : R.jetOrder + R.taylorOrder ≤ geometry.jetOrder
  side_weight_guard : R.minimumSideWeight ≤ geometry.sideWeight
  join_epsilon_guard : ∀ j, geometry.epsilon j ≤ R.maximumJoinEpsilon j
  /-- At the room points from the prescribed backstep before the working anchor on, the test is
  defined and its values lie in the request's larger ordinary box.
  Source: 04-calculus.tex:40–53,66–70. -/
  full_ordinary_range : ∀ sign j z, z ∈ (geometry.room sign j).domain →
    workingAnchor - R.backstep ≤ z.re →
    z ∈ ordinary.domain ∧ ordinary.value z ∈ R.ordinary.larger
  backstep_room : ordinary.start ≤ workingAnchor - R.backstep
  path_backstep : path.start ≤ workingAnchor - R.backstep
  /-- The angular rooms begin at the prescribed backstep before the working anchor, so every room
  point lies in the member's forward range and the working anchor lies in the root-band rooms.
  Source: 02-flags.tex:288–291; 04-calculus.tex:36,40–43,50. -/
  geometry_backstep : geometry.commonStart = workingAnchor - R.backstep

/-- For the run of free nodes just after a dependent node through its
leading child, the sum of the intervening gaps and the sum of their
speeds are small on the respective scales of the child. One threshold
serves every member on its original interval including the backstep.
In a saturated block the run is free after its last dependent node.
Source: 02-flags.tex:305–322,470–493, 03-separation.tex:91–100
and 04-calculus.tex:46–57,785–786. -/
def FamilyCapControl {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ι → PacketTest F n b R) : Prop :=
  ∀ d e c : Fin m, e.val = d.val + 1 → e < c → LeadingChild F d c →
    (∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) →
    ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, ∀ i u, U ≤ u → (T i).workingAnchor - R.backstep ≤ u →
      (T i).path.referenceLog e u - (T i).path.referenceLog c u ≤
        ε * Real.exp ((T i).path.referenceLog c u) ∧
      (T i).path.rate e u - (T i).path.rate c u ≤
        ε * Real.exp ((T i).path.referenceLog c u) * (T i).path.rate c u

namespace PacketTest

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

def input (T : PacketTest F n b R) (z : ℂ) : ComplexSpace (n + k) :=
  Fin.append (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j))

/-- Every room point lies strictly past the prescribed backstep before the working anchor. -/
theorem cut_lt_re_of_mem_room (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) : T.workingAnchor - R.backstep < z.re := by
  have h : (T.geometry.room sign j).start < z.re := hz.1
  rw [T.geometry.common_start sign j, T.geometry_backstep] at h
  exact h

/-- Every room point lies in the member's forward range. -/
theorem cut_le_re_of_mem_room (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) : T.workingAnchor - R.backstep ≤ z.re :=
  (T.cut_lt_re_of_mem_room hz).le

/-- Every real point past the common start lies past the prescribed backstep before the working
anchor. -/
theorem cut_lt_of_commonStart_lt (T : PacketTest F n b R) {u : ℝ}
    (hu : T.geometry.commonStart < u) : T.workingAnchor - R.backstep < u :=
  T.geometry_backstep.ge.trans_lt hu

/-- The common start lies before the working anchor. -/
theorem commonStart_lt_workingAnchor (T : PacketTest F n b R) :
    T.geometry.commonStart < T.workingAnchor := by
  rw [T.geometry_backstep]
  linarith [R.backstep_positive]

/-- Every real point past the prescribed backstep before the working anchor lies in the root-band
rooms. -/
theorem root_ray_of_cut_lt (T : PacketTest F n b R) (j : Fin m) (hroot : j.val = 0)
    (sign : Bool) {u : ℝ} (hu : T.workingAnchor - R.backstep < u) :
    (u : ℂ) ∈ (T.geometry.room sign j).domain :=
  T.geometry.root_ray j hroot sign u (by rw [T.geometry.common_start, T.geometry_backstep]; exact hu)

/-- Every real point from the working anchor on lies in the root-band rooms. -/
theorem root_ray_of_anchor_le (T : PacketTest F n b R) (j : Fin m) (hroot : j.val = 0)
    (sign : Bool) {u : ℝ} (hu : T.workingAnchor ≤ u) :
    (u : ℂ) ∈ (T.geometry.room sign j).domain :=
  T.root_ray_of_cut_lt j hroot sign (by linarith [R.backstep_positive])

/-- The test is defined at every room point, with values in the larger ordinary box. -/
theorem room_ordinary_range (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ R.ordinary.larger :=
  T.full_ordinary_range sign j z hz (T.cut_le_re_of_mem_room hz)

end PacketTest

/-- Common angular controls of a family before its other packet estimates.
Only positive entering bands need an anchor-relative start floor; the first
band has no entering exceptional constant.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
structure PacketFamilyAngularControls {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (tests : ι → PacketTest F n b R) where
  /-- One fixed backward allowance for the family. Source: 02-flags.tex:793–805. -/
  startFloor : ℝ
  /-- Positive entering bands start within that allowance of the anchor.
  Source: 02-flags.tex:802–805; 03-separation.tex:1092–1103. -/
  start_floor : ∀ i sign j, 0 < j.val →
    (tests i).path.anchor - startFloor ≤ ((tests i).geometry.room sign j).start
  /-- A common finite logarithmic exponent. Source: 04-calculus.tex:50–54. -/
  polylogBound : ℕ
  /-- The same exponent bound serves every member. Source: 04-calculus.tex:46–70. -/
  polylog_bound : ∀ i, (tests i).geometry.polylogPower ≤ polylogBound
  /-- A common polynomial buffer exponent of the fixed angular rooms.
  Source: 02-flags.tex:602–630; 03-separation.tex:46–54; 04-calculus.tex:46–50. -/
  bufferBound : ℕ
  /-- The same buffer exponent serves every member. Source: 04-calculus.tex:46–58. -/
  buffer_bound : ∀ i, (tests i).geometry.bufferPower ≤ bufferBound

/-- Raw growth of the ordinary derivative on the angular rooms of a family of tests, past a
numerical threshold: one constant `K` for the whole family bounds the logarithm of the derivative
of every member's ordinary value at every room point of its forward range (from the prescribed
backstep before its working anchor) where the threshold is met, by `K` times the real part of the
room's own scale plus the entering cost. This is the Taylor-error part of the common controls of a
controlled family on each member's full forward domain, for one finite request; a later request
may choose another constant.
Source: 04-calculus.tex:46–62. -/
def OrdinaryRoomGrowth {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (test : ι → PacketTest F n b R)
    (threshold : RateThreshold m) : Prop :=
  ∃ K : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((test i).geometry.room sign j).domain → (test i).workingAnchor - R.backstep ≤ z.re →
    threshold.Ready (test i).path z.re →
    Real.log (max 1 ‖deriv (test i).ordinary.value z‖) ≤
      K * ((((test i).geometry.determination sign j).scale j z).re +
        (test i).path.enteringExceptional j)

/-- Linear vertical drift of the ordinary values on the angular rooms of a family of tests: one
constant `C` for the whole family bounds, at every room point of the member's forward range (from
the prescribed backstep before its working anchor) at most one unit off the real axis, the
distance of a member's ordinary value from its real reference at the real part by `C` times
the height. This is the first-order part of the common complex Taylor-error constants of the
ordinary tests of one finite request on each member's full forward domain; a later request may
choose another constant.
Source: 04-calculus.tex:49–52,780–783. -/
def OrdinaryRoomDrift {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (test : ι → PacketTest F n b R) : Prop :=
  ∃ C : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((test i).geometry.room sign j).domain → (test i).workingAnchor - R.backstep ≤ z.re →
    |z.im| ≤ 1 →
    ‖(test i).ordinary.value z - fun l => ((test i).ordinary.real_reference z.re l : ℂ)‖ ≤
      C * |z.im|

/-- A bound of the positive-order ordinary jets by one modulus on the whole ordinary domain gives
the window bounds of `ControlledPacketTests.positive_jet_small` with that modulus for every
window length. Source: 04-calculus.tex:46–57,782–786. -/
theorem positive_jet_small_of_wholeRay {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {test : ι → PacketTest F n b R} {ω : VanishingModulus}
    (h : ∀ i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (test i).ordinary.domain →
      ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ ω.value u) :
    ∀ (L : ℝ) i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (test i).ordinary.domain → (test i).workingAnchor - R.backstep ≤ u →
        |u - (test i).path.anchor| ≤ L →
        ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤
          ((fun _ : ℝ => ω) L).value u :=
  fun _ i j a ha hM u hu _ _ => h i j a ha hM u hu

/-- A bound of the positive-order ordinary jets by one modulus on the forward range gives the
window bounds of `ControlledPacketTests.positive_jet_small` with that modulus for every window
length. Source: 04-calculus.tex:46–57,782–786. -/
theorem positive_jet_small_of_forwardRay {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {test : ι → PacketTest F n b R} {ω : VanishingModulus}
    (h : ∀ i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (test i).ordinary.domain →
      (test i).workingAnchor - R.backstep ≤ u →
        ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ ω.value u) :
    ∀ (L : ℝ) i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (test i).ordinary.domain → (test i).workingAnchor - R.backstep ≤ u →
        |u - (test i).path.anchor| ≤ L →
        ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤
          ((fun _ : ℝ => ω) L).value u :=
  fun _ i j a ha hM u hu hf _ => h i j a ha hM u hu hf

/-- Full-forward common controls for one request. Taylor comparisons are uniform on the full
forward domain, small jets on every fixed window about the anchors, while the later return to a
smaller box is individual.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,110–127. -/
structure ControlledPacketTests {m n k : ℕ} (F : FlagSignature m k) (b : Space n)
    (R : PacketRequest m n k b) (ι : Type) where
  test : ι → PacketTest F n b R
  /-- The unchanged ordinary domain contains the strip from the angular start, at the points from
  the prescribed backstep before the working anchor on.
  Source: 03-separation.tex:78–112;04-calculus.tex:40–77,745–786. -/
  ordinary_forward_strip : ∀ i (z : ℂ), (test i).geometry.commonStart < z.re →
    (test i).workingAnchor - R.backstep ≤ z.re →
    |z.im| < (test i).ordinary.halfWidth → z ∈ (test i).ordinary.domain
  /-- All angular rooms fit within the same member's ordinary width.
  Source: 04-calculus.tex:46–77,745–786. -/
  ordinary_room_width : ∀ i sign j z,
    z ∈ ((test i).geometry.room sign j).domain →
      |z.im| < (test i).ordinary.halfWidth
  /-- One fixed backward allowance for the family. Source: 02-flags.tex:793–805. -/
  startFloor : ℝ
  /-- Positive entering bands start within that allowance of the anchor.
  Source: 02-flags.tex:802–805; 03-separation.tex:1092–1103. -/
  start_floor : ∀ i sign j, 0 < j.val →
    (test i).path.anchor - startFloor ≤ ((test i).geometry.room sign j).start
  /-- Anchors of one controlled family are bounded below.
  Source: 02-flags.tex:826–830. -/
  anchorFloor : ℝ
  /-- The anchor bound holds for every member of the family.
  Source: 02-flags.tex:826–830. -/
  anchor_floor : ∀ i, -anchorFloor ≤ (test i).path.anchor
  /-- A common finite logarithmic exponent. Source: 04-calculus.tex:50–54. -/
  polylogBound : ℕ
  /-- The same exponent bound serves every member. Source: 04-calculus.tex:46–70. -/
  polylog_bound : ∀ i, (test i).geometry.polylogPower ≤ polylogBound
  /-- A common polynomial buffer exponent of the fixed angular rooms.
  Source: 02-flags.tex:602–630; 03-separation.tex:46–54; 04-calculus.tex:46–50. -/
  bufferBound : ℕ
  /-- The same buffer exponent serves every member. Source: 04-calculus.tex:46–58. -/
  buffer_bound : ∀ i, (test i).geometry.bufferPower ≤ bufferBound
  /-- Every selected path retains the global continuation formulas.
  Source: 02-flags.tex:288–336,389–392,429–487; 03-separation.tex:106–112,959–980;
  04-calculus.tex:46–77. -/
  free_rules : ∀ i, FollowsFreeRules (test i).path
  /-- The cap comparisons have common vanishing errors on the tested
  family, with tunings fixed on each individual path.
  Source: 02-flags.tex:305–322,470–493, 03-separation.tex:91–100
  and 04-calculus.tex:46–57,785–786. -/
  cap_control : FamilyCapControl test
  commonBound : ℝ
  commonBound_positive : 0 < commonBound
  /-- For each window length, one modulus tending to zero for the family.
  Source: 04-calculus.tex:46–57; 03-separation.tex:83–85,1147–1166,1350–1352. -/
  smallJets : ℝ → VanishingModulus
  threshold : RateThreshold m
  logarithm_comparisons : ∀ j : Fin m, ∃ e ∈ threshold.comparisons, e.1 = .logarithm j
  speed_comparisons : ∀ j : Fin m, ∃ e ∈ threshold.comparisons, e.1 = .speed j
  gap_comparisons : ∀ i j : Fin m, i < j → ∃ e ∈ threshold.comparisons,
    e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))
  speed_gap_comparisons : ∀ i j : Fin m, i < j → ∃ e ∈ threshold.comparisons,
    e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j))
  comparisons_diverge : ∀ i e, e ∈ threshold.comparisons →
    Tendsto (e.1.eval (test i).path) atTop atTop
  /-- The ordinary real jets through the request's order have one bound for the family on each
  member's forward range, from the prescribed backstep before its working anchor on.
  Source: 04-calculus.tex:50–53. -/
  ordinary_jet_bound : ∀ i j a, a ≤ R.jetOrder → ∀ u : ℝ,
    (u : ℂ) ∈ (test i).ordinary.domain → (test i).workingAnchor - R.backstep ≤ u →
      ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ commonBound
  /-- The positive-order ordinary jets are small on every fixed window about the members' anchors,
  from the prescribed forward start on: at points of the forward range within `L` of a member's
  anchor they are bounded by the modulus of window length `L`.
  Source: 04-calculus.tex:46–57; 03-separation.tex:83–85,1147–1166,1350–1352. -/
  positive_jet_small : ∀ (L : ℝ) i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ,
    (u : ℂ) ∈ (test i).ordinary.domain → (test i).workingAnchor - R.backstep ≤ u →
      |u - (test i).path.anchor| ≤ L →
      ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤
        (smallJets L).value u
  backgroundControl : ι → Bool → Fin m → Fin m → ControlledBackground R.taylorOrder
  /-- The background controls, with the common constant below, cover the room points of each
  member's forward range. Source: 02-flags.tex:352–364; 04-calculus.tex:50–53. -/
  background_domain : ∀ i sign j l,
    {z | z ∈ ((test i).geometry.room sign j).domain ∧ (test i).workingAnchor - R.backstep ≤ z.re} ⊆
      (backgroundControl i sign j l).domain
  background_value : ∀ i sign j l,
    Set.EqOn (backgroundControl i sign j l).value
      (fun z => ((test i).geometry.determination sign j).background z l)
        (((test i).geometry.room sign j).domain)
  background_reference : ∀ i sign j l u,
    (backgroundControl i sign j l).reference u = ((test i).path.referenceBackground u l : ℂ)
  background_bound : ∀ i sign j l, (backgroundControl i sign j l).constant ≤ commonBound
  geometry_bound : ∀ i, (test i).geometry.constant ≤ commonBound
  geometry_error : VanishingModulus
  /-- The flag errors have a common vanishing modulus on each member's forward range.
  Source: 04-calculus.tex:50–54. -/
  geometry_error_bound : ∀ i u, (test i).workingAnchor - R.backstep ≤ u →
    (test i).geometry.error.value u ≤ geometry_error.value u
  individual_return : ∀ W : Set (Space n), IsOpen W → b ∈ W →
    ∀ i, ∃ start : ℝ, ∀ u, start ≤ u → (test i).ordinary.real_reference u ∈ W
  /-- Raw growth of the ordinary derivative on the rooms past the family threshold, with one
  constant for the family (`OrdinaryRoomGrowth`).
  Source: 04-calculus.tex:46–62. -/
  ordinary_room_growth : OrdinaryRoomGrowth test threshold
  /-- Linear vertical drift of the ordinary values from their real references on the rooms, with
  one constant for the family (`OrdinaryRoomDrift`).
  Source: 04-calculus.tex:49–52,780–783. -/
  ordinary_room_drift : OrdinaryRoomDrift test
  /-- Differentiated Taylor comparison of the actual ordinary tests throughout the
  full forward angular rooms, at the Taylor order of the finite request.
  Source: 02-flags.tex:338–364; 04-calculus.tex:46–57,110–127,746–784. -/
  ordinary_derivative_taylor : OrdinaryDerivativeTaylor (fun i => (test i).ordinary)
    (fun i sign j => ((test i).geometry.room sign j).domain) R.taylorOrder

/-- Retain just the common angular controls. Source: 04-calculus.tex:46–70. -/
def ControlledPacketTests.angularControls {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : PacketFamilyAngularControls A.test where
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound

/-- Finite-jet equivalence concerns the same free path, the same complex
ordinary target, and real input jets. Higher path jets need not agree.
Source: 04-calculus.tex:223–229,663–694,927–939. -/
def TestsJetEquivalent {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (r : ℕ) (T : PacketTest F n b R)
    (U : PacketTest F n b R') (z : ℂ) : Prop :=
  T.path.freeLog = U.path.freeLog ∧ T.ordinary.value z = U.ordinary.value z ∧
    ∀ a, a ≤ r → ∀ i,
      realJet a (fun u => (T.ordinary.real_reference u i : ℂ)) z.re =
        realJet a (fun u => (U.ordinary.real_reference u i : ℂ)) z.re

/-- The background controls cover every room point of their member. -/
theorem ControlledPacketTests.room_subset_background_domain {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j l : Fin m) :
    ((A.test i).geometry.room sign j).domain ⊆ (A.backgroundControl i sign j l).domain :=
  fun _ hz => A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩

/-- The common error modulus bounds each member's geometry error at the real parts of its room
points. -/
theorem ControlledPacketTests.geometry_error_le_of_mem_room {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    (A.test i).geometry.error.value z.re ≤ A.geometry_error.value z.re :=
  A.geometry_error_bound i z.re ((A.test i).cut_le_re_of_mem_room hz)

end Hilbert16.Blueprint
