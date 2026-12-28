import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
/-!
# Uniform families of selected coupled prefixes (region-local carriers, not frozen)

The uniform first-leaf chain runs along one controlled family of selected histories at a time.
At every band it carries

* a controlled family of selected histories at one request (`ControlledHistoryFamily`),
* a family-level coupling and quantitative control over `ℕ` on that family (the existing
  `CoupledFamily` and `CoupledQuantitativeControl`, so the family-level analytic packages apply
  with `ι = ℕ`),
* the selected prefixes of the members (`SelectedCoupledFamily`, on the family's histories),
* the identity that each member's own coupling obeys the family's thresholds and constants.

Earlier-child upgrades carry common constants (`UniformChildUpgrade`): one precision, one
constant, one lower bound of the selected collar parameter, one readiness threshold over the
family's own expressions, and common controls of the selected collars and their states.
Per-path eventual estimates become estimates along `readyFilter`: for every member, wherever one
threshold over the family's own comparison expressions is ready.
Source: 03-separation.tex:91–112,1065–1116,1211–1299,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A threshold uses only comparison expressions of the family's own threshold.
Source: 03-separation.tex:91–112; 04-calculus.tex:36–52. -/
def familyGate {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1

/-- The positions which the family's own anchor-clock comparisons state at a member: past the
member's anchor by the value of each clock comparison of the family's threshold. The values are
fixed with the family. -/
def OwnClockReady {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (i : ι) (u : ℝ) : Prop :=
  ∀ e ∈ A.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
    (A.test i).path.anchor + e.2 ≤ u

/-- A threshold whose comparisons are clock-free or anchor clocks asking no more than a clock
comparison of the family's own threshold. -/
def ClockWithin {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, e.1.ClockFree ∨ (e.1 = RateExpression.sinceAnchor ∧
    ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor ∧ e.2 ≤ t.2)

/-- Eventually along `readyFilter A`: for every member and every time past the member's own start
and the family's own clock positions at which one clock-free threshold over the family's own
expressions is ready. A common far threshold is a threshold in the rate and gap inequalities, and
the estimates hold on each full forward domain once those hold (04-calculus.tex:59–68); the anchor
clock enters only at the fixed values of the family's own threshold, never at every level.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:40–43,59–68. -/
def readyFilter {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    Filter (ι × ℝ) :=
  ⨅ (H : RateThreshold m) (_ : familyGate A H) (_ : H.ClockFree),
    𝓟 {x | (A.test x.1).geometry.commonStart < x.2 ∧ OwnClockReady A x.1 x.2 ∧
      H.Ready (A.test x.1).path x.2}

/-- A set belongs to the ready filter once it holds past the starts and the own clock positions
wherever one gated clock-free threshold is ready. -/
theorem readyFilter_mem_of {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hfree : H.ClockFree) {X : Set (ι × ℝ)}
    (hX : ∀ i u, (A.test i).geometry.commonStart < u → OwnClockReady A i u →
      H.Ready (A.test i).path u → (i, u) ∈ X) :
    X ∈ readyFilter A := by
  refine mem_iInf_of_mem H (mem_iInf_of_mem hgate (mem_iInf_of_mem hfree ?_))
  rw [mem_principal]
  rintro ⟨i, u⟩ ⟨h₁, h₂, h₃⟩
  exact hX i u h₁ h₂ h₃

/-- The empty threshold is gated and clock-free. -/
theorem familyGate_nil {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : familyGate A (⟨[]⟩ : RateThreshold m) := by
  intro e he
  simp at he

theorem clockFree_nil : (⟨[]⟩ : RateThreshold m).ClockFree := by
  intro e he
  simp at he

/-- A single clock-free comparison is a clock-free threshold. -/
theorem clockFree_singleton {e : RateExpression m × ℝ} (h : e.1.ClockFree) :
    (⟨[e]⟩ : RateThreshold m).ClockFree := by
  intro e' he'
  rw [List.mem_singleton.mp he']
  exact h

/-- Along the ready filter the time is past each member's own start. -/
theorem readyFilter_start {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∀ᶠ x in readyFilter A, (A.test x.1).geometry.commonStart < x.2 :=
  readyFilter_mem_of A ⟨[]⟩ (familyGate_nil A) clockFree_nil (fun _ _ h _ _ => h)

/-- Along the ready filter the time is past the family's own clock positions. -/
theorem readyFilter_ownClock {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∀ᶠ x in readyFilter A, OwnClockReady A x.1 x.2 :=
  readyFilter_mem_of A ⟨[]⟩ (familyGate_nil A) clockFree_nil (fun _ _ _ h _ => h)

/-- A gated threshold whose clock comparisons ask no more than the family's own is ready along
the ready filter. -/
theorem readyFilter_ready {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hwithin : ClockWithin A H) :
    ∀ᶠ x in readyFilter A, H.Ready (A.test x.1).path x.2 := by
  classical
  let H₀ : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hgate₀ : familyGate A H₀ := fun e he => hgate e (List.mem_filter.mp he).1
  have hfree₀ : H₀.ClockFree := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  refine readyFilter_mem_of A H₀ hgate₀ hfree₀ (fun i u _ hown h₀ => ?_)
  intro e he
  rcases hwithin e he with hcf | ⟨hclock, t, ht, htclock, hle⟩
  · exact h₀ e (List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩)
  · have hpos := hown t ht htclock
    rw [hclock]
    simp only [RateExpression.eval]
    linarith

/-- A gated clock-free threshold is ready along the ready filter. -/
theorem readyFilter_ready_of_clockFree {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hfree : H.ClockFree) :
    ∀ᶠ x in readyFilter A, H.Ready (A.test x.1).path x.2 :=
  readyFilter_mem_of A H hgate hfree (fun _ _ _ _ h => h)

/-- A point of a room of a test lies past the test's common start. -/
theorem commonStart_lt_of_domain {R : PacketRequest m n k b} {T : PacketTest F n b R} {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    T.geometry.commonStart < z.re := by
  rw [← T.geometry.common_start sign j]
  exact hz.1

/-- A point of a collar of a test lies past the test's common start. -/
theorem commonStart_lt_of_collar {R : PacketRequest m n k b} {T : PacketTest F n b R} {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    T.geometry.commonStart < z.re :=
  commonStart_lt_of_domain hz.1

/-- A clock-free threshold asks no clock at all. -/
theorem ClockWithin.of_clockFree {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {H : RateThreshold m} (h : H.ClockFree) :
    ClockWithin A H :=
  fun e he => Or.inl (h e he)

/-- Concatenated thresholds keep the bound on their clock comparisons. -/
theorem ClockWithin.append {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {l₁ l₂ : List (RateExpression m × ℝ)}
    (h₁ : ClockWithin A ⟨l₁⟩) (h₂ : ClockWithin A ⟨l₂⟩) : ClockWithin A ⟨l₁ ++ l₂⟩ := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

/-- A single clock-free comparison asks no clock. -/
theorem ClockWithin.singleton {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {e : RateExpression m × ℝ} (h : e.1.ClockFree) :
    ClockWithin A ⟨[e]⟩ :=
  ClockWithin.of_clockFree (clockFree_singleton h)

/-- The family's own threshold is ready along the ready filter when its expressions are clock-free
or the anchor clock. -/
theorem clockWithin_own {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) :
    ClockWithin A A.threshold := by
  intro e he
  rcases split e he with hcf | hcl
  · exact Or.inl hcf
  · exact Or.inr ⟨hcl, e, he, hcl, le_rfl⟩

/-- The set of the ready filter at one gated clock-free threshold: past the member's start and
the family's own clock positions, where the threshold is ready. -/
def readySet {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Set (ι × ℝ) :=
  {x | (A.test x.1).geometry.commonStart < x.2 ∧ OwnClockReady A x.1 x.2 ∧
    H.Ready (A.test x.1).path x.2}

/-- Membership in the ready filter, unwound: a set is a member exactly when, past the starts and
the family's own clock positions, some gated clock-free threshold's readiness forces it. The gated
clock-free thresholds are directed under concatenation of comparison lists.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:59–68. -/
theorem mem_readyFilter_iff {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {T : Set (ι × ℝ)} :
    T ∈ readyFilter A ↔
      ∃ H : RateThreshold m, familyGate A H ∧ H.ClockFree ∧
        ∀ i u, (A.test i).geometry.commonStart < u → OwnClockReady A i u →
          H.Ready (A.test i).path u → (i, u) ∈ T := by
  have heq : readyFilter A =
      ⨅ H : {H : RateThreshold m // familyGate A H ∧ H.ClockFree}, 𝓟 (readySet A H.1) := by
    simp only [readyFilter, readySet, iInf_subtype, iInf_and]
  have hne : Nonempty {H : RateThreshold m // familyGate A H ∧ H.ClockFree} :=
    ⟨⟨⟨[]⟩, familyGate_nil A, clockFree_nil⟩⟩
  have hdir : Directed (· ≥ ·) (fun H : {H : RateThreshold m // familyGate A H ∧ H.ClockFree} =>
      𝓟 (readySet A H.1)) := by
    rintro ⟨H₁, h₁, f₁⟩ ⟨H₂, h₂, f₂⟩
    refine ⟨⟨⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      exact (List.mem_append.mp he).elim (h₁ e) (h₂ e)
    · intro e he
      exact (List.mem_append.mp he).elim (f₁ e) (f₂ e)
    · refine principal_mono.mpr ?_
      rintro x ⟨hs, ho, hx⟩
      exact ⟨hs, ho, fun e he => hx e (List.mem_append_left _ he)⟩
    · refine principal_mono.mpr ?_
      rintro x ⟨hs, ho, hx⟩
      exact ⟨hs, ho, fun e he => hx e (List.mem_append_right _ he)⟩
  rw [heq, mem_iInf_of_directed hdir]
  constructor
  · rintro ⟨⟨H, hgate, hfree⟩, hT⟩
    refine ⟨H, hgate, hfree, fun i u hs ho hu => ?_⟩
    exact hT ⟨hs, ho, hu⟩
  · rintro ⟨H, hgate, hfree, hP⟩
    refine ⟨⟨H, hgate, hfree⟩, ?_⟩
    rintro ⟨i, u⟩ ⟨hs, ho, hu⟩
    exact hP i u hs ho hu

/-- Eventually along the ready filter means: one gated threshold whose clock comparisons ask no
more than the family's own, whose readiness past each member's start gives the statement.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:59–68. -/
theorem eventually_readyFilter_iff {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (P : ι × ℝ → Prop) :
    (∀ᶠ x in readyFilter A, P x) ↔
      ∃ H : RateThreshold m, familyGate A H ∧ ClockWithin A H ∧
        ∀ i u, (A.test i).geometry.commonStart < u → H.Ready (A.test i).path u → P (i, u) := by
  classical
  constructor
  · intro h
    obtain ⟨H₀, hgate₀, hfree₀, hP⟩ := (mem_readyFilter_iff A).mp h
    let own : List (RateExpression m × ℝ) :=
      A.threshold.comparisons.filter (fun e => e.1 = RateExpression.sinceAnchor)
    refine ⟨⟨H₀.comparisons ++ own⟩, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hgate₀ e he
      · exact ⟨e, (List.mem_filter.mp he).1, rfl⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (hfree₀ e he)
      · have hc : e.1 = RateExpression.sinceAnchor := of_decide_eq_true (List.mem_filter.mp he).2
        exact Or.inr ⟨hc, e, (List.mem_filter.mp he).1, hc, le_rfl⟩
    · intro i u hs hu
      refine hP i u hs ?_ (fun e he => hu e (List.mem_append_left _ he))
      intro e he hc
      have h := hu e (List.mem_append_right _ (List.mem_filter.mpr ⟨he, decide_eq_true hc⟩))
      rw [hc] at h
      simp only [RateExpression.eval] at h
      linarith
  · rintro ⟨H, hgate, hwithin, hP⟩
    filter_upwards [readyFilter_start A, readyFilter_ready A H hgate hwithin] with x hs hx
    exact hP x.1 x.2 hs hx

/-- The family-level coupling at level `p` along one controlled family of selected histories: a
coupling and quantitative control over `ℕ` on the family, the members' selected prefixes on the
family's histories, and the members' own couplings under the family's far threshold, packet
threshold and common constants.
Source: 03-separation.tex:78–112,270–294,1211–1287,1335–1427. -/
structure UniformCoupling {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m) (ell : Space m) where
  coupled : CoupledFamily S.family S.evaluation p ell
  control : CoupledQuantitativeControl coupled
  selection : SelectedCoupledFamily D.pathSupply coupled
  history : ∀ q, (selection.selected q).history = S.history q
  far : ∀ q, (selection.selected q).control.far.threshold = control.far.threshold
  threshold : ∀ q, (selection.selected q).coupled.bounds.threshold = coupled.bounds.threshold
  source_count : ∀ q sign,
    ((selection.selected q).coupled.packet () sign).sourceCount ≤ coupled.sourceCount
  source_precision : ∀ q sign i,
    coupled.sourcePrecision ≤ (((selection.selected q).coupled.packet () sign).source i).precision
  source_prefactor : ∀ q sign i,
    (((selection.selected q).coupled.packet () sign).source i).prefactor ≤ coupled.commonBound
  source_cost : ∀ q sign i,
    coupled.sourcePrecision ≤ (((selection.selected q).coupled.packet () sign).source i).costLower
  join_precision : ∀ q sign,
    coupled.sourcePrecision ≤ ((selection.selected q).coupled.packet () sign).joinPrecision
  join_constant : ∀ q sign,
    ((selection.selected q).coupled.packet () sign).joinConstant ≤ coupled.commonBound
  /-- The members carry the family's constants, control powers, growth and source envelope. -/
  common_bound : ∀ q, (selection.selected q).coupled.commonBound = coupled.commonBound
  source_precision_eq : ∀ q,
    (selection.selected q).coupled.sourcePrecision = coupled.sourcePrecision
  source_count_eq : ∀ q, (selection.selected q).coupled.sourceCount = coupled.sourceCount
  bounds_constant : ∀ q, (selection.selected q).coupled.bounds.constant = coupled.bounds.constant
  family_common_bound : ∀ q,
    (D.pathSupply.state (selection.selected q).history).family.commonBound = S.family.commonBound
  control_polylog : ∀ q, (selection.selected q).control.polylogPower = control.polylogPower
  control_buffer : ∀ q, (selection.selected q).control.bufferPower = control.bufferPower
  growth_restrict : ∀ (growth : CoupledGrowth coupled) q,
    ∃ growth' : CoupledGrowth (selection.selected q).coupled,
      growth'.constant = growth.constant ∧ growth'.backstep = growth.backstep ∧
        growth'.threshold = growth.threshold
  envelope_restrict : ∀ (envelope : CoupledSourceEnvelope coupled) q,
    ∃ envelope' : CoupledSourceEnvelope (selection.selected q).coupled,
      envelope'.costConstant = envelope.costConstant ∧ envelope'.amplitude = envelope.amplitude ∧
        envelope'.far.threshold = envelope.far.threshold

/-- A uniform family of selected coupled prefixes at level `p`: one request, a controlled family
of selected histories at it, and the family-level coupling along it. The request's collar window
is at least `2` already at the first band (the root request raises it), so that every later
coupling of the chain has the window of positive depth (`collar_window`; later requests keep it).
The family lists the anchor clock (successor families do), and its working anchors lie within one
offset after the path anchors (the seed's paths are anchored at its working anchors and successor
shifts are common): a threshold over the family's expressions with the clock is ready beyond every
member's working anchor plus one allowance ("sufficiently far starts"). The family is certified by
the production (the seed is, and certified successor families are), so the successor clause
applies along it.
Source: 03-separation.tex:78–112,270–294,483–494,1211–1287,1335–1427,1380–1392. -/
structure UniformPrefixFamily (D : PacketData C) (p : Fin m) (ell : Space m) where
  request : PacketRequest m n k b
  source : ControlledHistoryFamily D request
  coupling : UniformCoupling source p ell
  window : 2 ≤ request.collarWindowConstant
  clock : ∃ t ∈ source.family.threshold.comparisons,
    t.1 = RateExpression.sinceAnchor
  anchor_offset : ∃ M : ℝ, ∀ q,
    (source.family.test q).workingAnchor ≤ (source.family.test q).path.anchor + M
  certified : D.uniform_forward_anchors.certified request source

namespace UniformPrefixFamily

variable {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The selected prefix of member `q`. -/
abbrev member (P : UniformPrefixFamily D p ell) (q : ℕ) : SelectedCoupledPrefix D.pathSupply p ell :=
  P.coupling.selection.selected q

end UniformPrefixFamily

/-- The upgrades of one earlier child along a uniform prefix family, with common constants:
one constant and precision of the raw bounds, one lower bound of the selected collar parameter
at band `p`, one readiness threshold over the family's own expressions dominating every
member's upgrade threshold, and common controls of the selected collars: their states form one
controlled family at one request, and the selected narrowings have one error modulus and common
geometry bounds. These are the "common sufficiently vertical collars and residual positive join
precisions" chosen first in the uniform chain.
Source: 03-separation.tex:901–907,1065–1092,1243–1256,1336–1427 (1378–1380). -/
structure UniformChildUpgrade {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) where
  upgrade : ∀ q, EarlierChildUpgrade (P.member q) c
  constant : ℝ
  constant_bound : ∀ q, (upgrade q).constant ≤ constant
  precision : ℝ
  precision_positive : 0 < precision
  precision_bound : ∀ q, precision ≤ (upgrade q).precision
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  epsilon_bound : ∀ q, epsilon ≤ (upgrade q).selected.geometry.epsilon p
  /-- Below `p` the selected geometries keep the members' collar parameters (`inner_epsilon` of the
  narrowing, retained joins of the contour state), so one lower bound serves every band `i ≤ p`. -/
  epsilon_inner : ∀ q (i : Fin m), i < p → epsilon ≤ (upgrade q).selected.geometry.epsilon i
  far : RateThreshold m
  far_gate : familyGate P.source.family far
  far_ready : ∀ q u, far.Ready (P.source.family.test q).path u →
    (upgrade q).far.threshold.Ready (P.member q).test.path u
  contourRequest : PacketRequest m n k b
  contour : ControlledPacketTests F b contourRequest ℕ
  contour_request : ∀ q, (D.pathSupply.state (upgrade q).contourHistory).request = contourRequest
  contour_test : ∀ q,
    HEq ((D.pathSupply.state (upgrade q).contourHistory).family.test ()) (contour.test q)
  selectedError : VanishingModulus
  selected_error : ∀ q u, (upgrade q).selected.geometry.commonStart < u →
    (upgrade q).selected.geometry.error.value u ≤ selectedError.value u
  selectedBound : ℝ
  selected_bound : ∀ q, (upgrade q).selected.geometry.constant ≤ selectedBound
  selected_weight : ∀ q, (upgrade q).selected.geometry.sideWeight ≤ selectedBound
  selectedPolylog : ℕ
  selected_polylog : ∀ q, (upgrade q).selected.geometry.polylogPower ≤ selectedPolylog
  selectedBuffer : ℕ
  selected_buffer : ∀ q, (upgrade q).selected.geometry.bufferPower ≤ selectedBuffer

/-- Every earlier child of `a` is upgraded along the family with common constants.
Source: 03-separation.tex:1080–1092,1240–1256,1336–1427. -/
abbrev UniformEarlierUpgrades {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) :=
  ∀ c ∈ earlierChildSet C p ell a, UniformChildUpgrade P c

/-- The member-wise earlier upgrades of a uniform family of upgrades. -/
def UniformEarlierUpgrades.upgrades {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : UniformPrefixFamily D p ell} {a : ℝ} (U : UniformEarlierUpgrades P a) (q : ℕ) :
    EarlierChildrenUpgraded (P.member q) a :=
  fun c hc => (U c hc).upgrade q

/-- A uniform first-leaf chain along one controlled family of selected histories: a uniform
prefix family at every band of the first paired exponent, the uniform earlier upgrades and the
members' child isolations between consecutive bands, on the same paths and lifts as the family
and with ordinary rooms inside its room (each successor request may shrink the room finitely
often, 03-separation.tex:91–112); at every band the working anchors are the family's moved by one
common nonnegative shift (the successor shifts of the upgraded levels). The terminal step is
separate.
Source: 03-separation.tex:91–112,1065–1116,1211–1299,1336–1427,1380–1392. -/
structure UniformFirstLeafChain (D : PacketData C) (ν : Retest.FlagExponent m)
    {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R) where
  node : ∀ p : Fin m, UniformPrefixFamily D p (exponentCoordinates m ν)
  extension : LaterRequestExtension R (node C.firstBand).request
  ordinary : ∀ p, (node p).request.ordinary.larger ⊆ R.ordinary.larger
  same_path : ∀ p q, SamePacketPath (S.family.test q) ((node p).source.family.test q)
  anchor : ∀ p, ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ q,
    ((node p).source.family.test q).workingAnchor = (S.family.test q).workingAnchor + ρ
  lifts : ∀ p q, ((node p).source.evaluation q).lift = (S.evaluation q).lift
  earlier : ∀ p, p.val + 1 < m →
    UniformEarlierUpgrades (node p) (exponentCoordinates m ν p)
  step : ∀ p (hp : p.val + 1 < m) q,
    ChildIsolation ((node p).member q) (exponentCoordinates m ν p) ((earlier p hp).upgrades q) hp
  step_next : ∀ p (hp : p.val + 1 < m) q,
    HEq (step p hp q).next ((node ⟨p.val + 1, hp⟩).member q)

end Hilbert16.Separation
