import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The later answers of a solved list

A later request of some solved members asks new items. The old answer pays them with kept old items, which it is asked again with, in
an old room which fits them. The ordinary domains listed for an item of a solved member are the points whose image on the graph lies well
inside the old domains of the kept items of the item; for a transition also of the kept items of the uses of its children, up to the
integer ceiling of its budget. A later room which fits the new items then lies so close to the ordinary point that the old answer keeps a
room about its image.
Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:34–77,280–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-! ### The children of transitions -/

section Children

variable {T : Type}

theorem closeChildren_closed (K : PacketCore T F n b) (Q : PacketRequest m n k b) : ClosedItems K (closeChildren K Q) where
  main t ht a ha := List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, mainChildUse_mem ha⟩)
  background l sign j t ht at' a ha := List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, backgroundChildUse_mem at' ha⟩)

theorem demands_closeChildren (K : PacketCore T F n b) (Q : PacketRequest m n k b) : DemandsIn Q (closeChildren K Q) :=
  ⟨subset_rfl, subset_rfl, fun _ h => List.mem_append_left _ h, fun _ h => h, subset_rfl, fun _ h => h⟩

end Children

/-! ### Rooms -/

section Rooms

variable {T : Type} {N : ℕ} {c : Space N}

/-- Inside every ordinary room lies one which fits given demands of finitely many cores. -/
theorem exists_room_fitting (pairs : List (PacketCore T F N c × PacketRequest m N k c)) (room : OrdinaryRoom N c) :
    ∃ small : OrdinaryRoom N c, small.smaller ⊆ room.smaller ∧ small.larger ⊆ room.larger ∧
      ∀ p ∈ pairs, FitsAll p.1 small p.2 := by
  induction pairs with
  | nil => exact ⟨room, subset_rfl, subset_rfl, fun p h => (List.not_mem_nil h).elim⟩
  | cons p pairs ih =>
    obtain ⟨mid, s₁, l₁, fit⟩ := ih
    obtain ⟨small, s₂, l₂, fitp⟩ := exists_fittingRoom p.1 p.2 mid
    refine ⟨small, s₂.trans s₁, l₂.trans l₁, fun p' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact fitp
    · exact (fit p' h).demands (closure_mono l₂) subset_rfl (fun _ h => h) fun _ h => h

/-- An ordinary room cut to balls about the germ point: the smaller box to a radius, the larger one to nine times it. -/
def cutRoom (O : OrdinaryRoom N c) {r : ℝ} (r0 : 0 < r) : OrdinaryRoom N c where
  smaller := O.smaller ∩ Metric.ball (fun j => (c j : ℂ)) r
  larger := O.larger ∩ Metric.ball (fun j => (c j : ℂ)) (9 * r)
  smaller_open := O.smaller_open.inter Metric.isOpen_ball
  larger_open := O.larger_open.inter Metric.isOpen_ball
  smaller_convex := O.smaller_convex.inter (convex_ball _ _)
  larger_convex := O.larger_convex.inter (convex_ball _ _)
  contains_germ := ⟨O.contains_germ, Metric.mem_ball_self r0⟩
  compact_closure := O.compact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  larger_compact_closure := O.larger_compact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  closure_inside := fun z hz => by
    have h := closure_inter_subset_inter_closure _ _ hz
    have h2 := Metric.closure_ball_subset_closedBall h.2
    rw [Metric.mem_closedBall] at h2
    exact ⟨O.closure_inside h.1, Metric.mem_ball.mpr (by linarith)⟩
  slack := min O.slack (8 * r)
  slack_positive := lt_min O.slack_positive (by positivity)
  slack_ball := fun z hz y hy => by
    have h := closure_inter_subset_inter_closure _ _ hz
    have h2 := Metric.closure_ball_subset_closedBall h.2
    rw [Metric.mem_closedBall] at h2
    rw [Metric.mem_ball] at hy
    have s1 := min_le_left O.slack (8 * r)
    have s2 := min_le_right O.slack (8 * r)
    refine ⟨O.slack_ball z h.1 (Metric.mem_ball.mpr (by linarith)), Metric.mem_ball.mpr ?_⟩
    have := dist_triangle y z (fun j => (c j : ℂ))
    linarith

theorem closedBall_cutRoom {O : OrdinaryRoom N c} {r : ℝ} (r0 : 0 < r)
    (h : Metric.closedBall (fun j => (c j : ℂ)) (8 * r) ⊆ O.larger) :
    Metric.closedBall (fun j => (c j : ℂ)) (8 * r) ⊆ (cutRoom O r0).larger := fun z hz => by
  refine ⟨h hz, Metric.mem_ball.mpr ?_⟩
  rw [Metric.mem_closedBall] at hz
  linarith

theorem closure_cutRoom (O : OrdinaryRoom N c) {r : ℝ} (r0 : 0 < r) :
    closure (cutRoom O r0).larger ⊆ Metric.ball (fun j => (c j : ℂ)) (16 * r) := fun z hz => by
  have h := closure_mono (inter_subset_right : O.larger ∩ Metric.ball (fun j => (c j : ℂ)) (9 * r) ⊆ _) hz
  have h2 := Metric.closure_ball_subset_closedBall h
  rw [Metric.mem_closedBall] at h2
  exact Metric.mem_ball.mpr (by linarith)

/-- The least of a value and finitely many others. -/
def leastOf (r : ℝ) (l : List ℝ) : ℝ := l.foldr min r

theorem leastOf_le_self (r : ℝ) (l : List ℝ) : leastOf r l ≤ r := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (min_le_right _ _).trans ih

theorem leastOf_le {r : ℝ} {l : List ℝ} {a : ℝ} (h : a ∈ l) : leastOf r l ≤ a := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem leastOf_mem (r : ℝ) (l : List ℝ) : leastOf r l = r ∨ leastOf r l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    show min a (leastOf r l) = r ∨ min a (leastOf r l) ∈ a :: l
    rcases min_choice a (leastOf r l) with h | h <;> rw [h]
    · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons.mpr (Or.inr h'))

theorem leastOf_pos {r : ℝ} {l : List ℝ} (r0 : 0 < r) (pos : ∀ a ∈ l, 0 < a) : 0 < leastOf r l := by
  rcases leastOf_mem r l with h | h
  · rw [h]
    exact r0
  · exact pos _ h

/-- A room fits new demands when every new item lies among demands which a room with a larger closure fits.
Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77`. -/
theorem fits_of_cover {K : PacketCore T F N c} {O R' : PacketRequest m N k c} {room : OrdinaryRoom N c}
    (labels : ∀ y ∈ R'.labels, y ∉ O.labels → ∃ (Ω : OrdinaryRoom N c) (Q : PacketRequest m N k c), FitsAll K Ω Q ∧
      closure room.larger ⊆ closure Ω.larger ∧ y ∈ Q.labels)
    (uses : ∀ y ∈ R'.domainUses, y ∉ O.domainUses → ∃ (Ω : OrdinaryRoom N c) (Q : PacketRequest m N k c), FitsAll K Ω Q ∧
      closure room.larger ⊆ closure Ω.larger ∧ y ∈ Q.domainUses)
    (transitions : ∀ t ∈ R'.transitions, t ∉ O.transitions → ∃ (Ω : OrdinaryRoom N c) (Q : PacketRequest m N k c),
      FitsAll K Ω Q ∧ closure room.larger ⊆ closure Ω.larger ∧ t ∈ Q.transitions)
    (named : ∀ A ∈ R'.ordinaryDomainRequirements, A ∉ O.ordinaryDomainRequirements → closure room.larger ⊆ A) :
    OrdinaryRoomFits K (O.withRoom room) R' := by
  refine ⟨fun sign α last new => ?_, named, fun A new => ?_⟩
  · rcases new with ⟨h, fresh⟩ | ⟨w, h, fresh, rest⟩ | ⟨t, h, fresh, rest⟩
    · obtain ⟨Ω, Q, fit, sub, hy⟩ := labels _ h fresh
      exact sub.trans (fit.1 sign α last (Or.inl ⟨hy, Finset.notMem_empty _⟩))
    · obtain ⟨Ω, Q, fit, sub, hy⟩ := uses w h fresh
      exact sub.trans (fit.1 sign α last (Or.inr (Or.inl ⟨w, hy, List.not_mem_nil, rest⟩)))
    · obtain ⟨Ω, Q, fit, sub, hy⟩ := transitions t h fresh
      exact sub.trans (fit.1 sign α last (Or.inr (Or.inr ⟨t, hy, List.not_mem_nil, rest⟩)))
  · rcases new with ⟨t, h, fresh, rest⟩ | ⟨x, h, fresh, rest⟩ | ⟨w, h, fresh, rest⟩
    · obtain ⟨Ω, Q, fit, sub, hy⟩ := transitions t h fresh
      exact sub.trans (fit.2.2 A (Or.inl ⟨t, hy, List.not_mem_nil, rest⟩))
    · obtain ⟨Ω, Q, fit, sub, hy⟩ := labels x h fresh
      exact sub.trans (fit.2.2 A (Or.inr (Or.inl ⟨x, hy, Finset.notMem_empty _, rest⟩)))
    · obtain ⟨Ω, Q, fit, sub, hy⟩ := uses w h fresh
      exact sub.trans (fit.2.2 A (Or.inr (Or.inr ⟨w, hy, List.not_mem_nil, rest⟩)))

/-- A later room which fits the new demands of a member fits all its demands with the uses of the children of their transitions, when
the earlier demands are closed, their room is larger and fits them, and the domains listed for a transition contain those listed for the
uses of its children. Source: `03-separation.tex:91–98,132–147,1146–1162`; `04-calculus.tex:46–77`. -/
theorem fitsAll_closeChildren {K : PacketCore T F N c} {O R' : PacketRequest m N k c} {room roomO : OrdinaryRoom N c}
    (old : FitsAll K roomO O) (closed : ClosedItems K O) (demands : DemandsIn O R')
    (larger : closure room.larger ⊆ closure roomO.larger) (new : OrdinaryRoomFits K (O.withRoom room) R')
    (listed : ∀ t w, w ∈ childUses K t → ∀ U ∈ K.useDomains w, U ∈ K.transitionDomains t) :
    FitsAll K room (closeChildren K R') := by
  classical
  have childOld : ∀ t ∈ O.transitions, ∀ w ∈ childUses K t, w ∈ O.domainUses := by
    intro t ht w hw
    rcases childUses_cases hw with ⟨a, ha, lt, rfl⟩ | ⟨l, sign, j, a, at', ha, lt, rfl⟩
    · exact closed.main t ht a (mem_sourcePrefixTruncation.mpr ⟨ha, lt⟩)
    · exact closed.background l sign j t ht at' a (mem_sourcePrefixTruncation.mpr ⟨ha, lt⟩)
  refine ⟨fun sign α last h => ?_, fun A h => (List.not_mem_nil h).elim, fun A h => ?_⟩
  · rcases h with ⟨h, -⟩ | ⟨w, h, -, rest⟩ | ⟨t, h, -, rest⟩
    · by_cases before : (sign, α) ∈ O.labels
      · exact larger.trans (old.1 sign α last (Or.inl ⟨before, Finset.notMem_empty _⟩))
      · exact new.1 sign α last (Or.inl ⟨h, before⟩)
    · rcases List.mem_append.mp h with h | h
      · by_cases before : w ∈ O.domainUses
        · exact larger.trans (old.1 sign α last (Or.inr (Or.inl ⟨w, before, List.not_mem_nil, rest⟩)))
        · exact new.1 sign α last (Or.inr (Or.inl ⟨w, h, before, rest⟩))
      · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp h
        by_cases before : t ∈ O.transitions
        · exact larger.trans (old.1 sign α last (Or.inr (Or.inl ⟨w, childOld t before w hw, List.not_mem_nil, rest⟩)))
        · refine new.1 sign α last (Or.inr (Or.inr ⟨t, ht, before, ?_⟩))
          obtain ⟨hs, hl⟩ := rest
          rcases childUses_cases hw with ⟨a, ha, lt, rfl⟩ | ⟨l, sign', j, a, -, ha, lt, rfl⟩
          · subst hs
            exact ⟨a, lt, Or.inl ⟨rfl, ha, hl.symm⟩⟩
          · subst hs
            exact ⟨a, lt, Or.inr ⟨j, l, ha, hl.symm⟩⟩
    · by_cases before : t ∈ O.transitions
      · exact larger.trans (old.1 sign α last (Or.inr (Or.inr ⟨t, before, List.not_mem_nil, rest⟩)))
      · exact new.1 sign α last (Or.inr (Or.inr ⟨t, h, before, rest⟩))
  · rcases h with ⟨t, h, -, hU⟩ | ⟨x, h, -, hU⟩ | ⟨w, h, -, hU⟩
    · by_cases before : t ∈ O.transitions
      · exact larger.trans (old.2.2 A (Or.inl ⟨t, before, List.not_mem_nil, hU⟩))
      · exact new.2.2 A (Or.inl ⟨t, h, before, hU⟩)
    · by_cases before : x ∈ O.labels
      · exact larger.trans (old.2.2 A (Or.inr (Or.inl ⟨x, before, Finset.notMem_empty _, hU⟩)))
      · exact new.2.2 A (Or.inr (Or.inl ⟨x, h, before, hU⟩))
    · rcases List.mem_append.mp h with h | h
      · by_cases before : w ∈ O.domainUses
        · exact larger.trans (old.2.2 A (Or.inr (Or.inr ⟨w, before, List.not_mem_nil, hU⟩)))
        · exact new.2.2 A (Or.inr (Or.inr ⟨w, h, before, hU⟩))
      · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp h
        by_cases before : t ∈ O.transitions
        · exact larger.trans (old.2.2 A (Or.inr (Or.inr ⟨w, childOld t before w hw, List.not_mem_nil, hU⟩)))
        · exact new.2.2 A (Or.inl ⟨t, ht, before, listed t w hw A hU⟩)

/-- The request with the items of an item set on a room, and no other demands. -/
def ItemSet.request (I : ItemSet m) (room : OrdinaryRoom N c) : PacketRequest m N k c :=
  { PacketRequest.empty room with labels := I.labels, domainUses := I.uses, transitions := I.transitions }

/-- Finitely many cores fit the items of item sets in every room whose larger box has its closure in one ball about the germ point.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–57`. -/
theorem exists_fitRadius (cores : Fin v → PacketCore T F N c) (I : Fin v → ItemSet m) :
    ∃ β : ℝ, 0 < β ∧ (∀ x, ∀ ρ ∈ (I x).radii, β ≤ ρ) ∧
      ∀ room : OrdinaryRoom N c, closure room.larger ⊆ Metric.ball (fun j => (c j : ℂ)) β →
      ∀ x, FitsAll (cores x) room ((I x).request room) := by
  have base := concentricRoom c (one_pos : (0 : ℝ) < 1)
  choose Ω _ _ fit using fun x => exists_fittingRoom (cores x) ((I x).request (k := k) base) base
  have opened : IsOpen (⋂ x, (Ω x).larger) := isOpen_iInter_of_finite fun x => (Ω x).larger_open
  have germ : (fun j => (c j : ℂ)) ∈ ⋂ x, (Ω x).larger :=
    mem_iInter.mpr fun x => (Ω x).closure_inside (subset_closure (Ω x).contains_germ)
  obtain ⟨β, β0, hβ⟩ := Metric.isOpen_iff.mp opened _ germ
  let l : List ℝ := (List.finRange v).flatMap fun x => (I x).radii
  refine ⟨leastOf β l, leastOf_pos β0 fun a ha => ?_, fun x ρ hρ => leastOf_le (List.mem_flatMap.mpr ⟨x, List.mem_finRange x, hρ⟩),
    fun room h x => (fit x).demands ?_ subset_rfl (fun _ h => h) fun _ h => h⟩
  · obtain ⟨x, -, ha⟩ := List.mem_flatMap.mp ha
    exact (I x).radii_pos a ha
  · exact (h.trans (Metric.ball_subset_ball (leastOf_le_self β l))).trans
      ((hβ.trans (iInter_subset _ x)).trans subset_closure)

/-- A radius of a ball about the germ point in which finitely many cores fit the items of item sets. -/
def fitRadius (cores : Fin v → PacketCore T F N c) (I : Fin v → ItemSet m) : ℝ :=
  Classical.choose (exists_fitRadius cores I)

theorem fitRadius_pos (cores : Fin v → PacketCore T F N c) (I : Fin v → ItemSet m) : 0 < fitRadius cores I :=
  (Classical.choose_spec (exists_fitRadius cores I)).1

theorem fitRadius_le (cores : Fin v → PacketCore T F N c) (I : Fin v → ItemSet m) (x : Fin v) {ρ : ℝ} (h : ρ ∈ (I x).radii) :
    fitRadius cores I ≤ ρ :=
  (Classical.choose_spec (exists_fitRadius cores I)).2.1 x ρ h

theorem fits_of_fitRadius {cores : Fin v → PacketCore T F N c} {I : Fin v → ItemSet m} {room : OrdinaryRoom N c}
    (h : closure room.larger ⊆ Metric.ball (fun j => (c j : ℂ)) (fitRadius cores I)) (x : Fin v) :
    FitsAll (cores x) room ((I x).request room) :=
  (Classical.choose_spec (exists_fitRadius cores I)).2.2 room h x

end Rooms

/-! ### The listed domains of the solved members -/

section Lists

/-- The ordinary points whose image on the graph lies in the ball about the old germ point of a sixteenth of a radius. -/
def trialSet (G : LiftedImplicitGraph S R B) (ρ : ℝ) : Set (ComplexSpace n) :=
  G.ordinary.complexDomain ∩ G.ordinary.complexInput ⁻¹' Metric.ball (germPoint b u) (ρ / 16)

theorem trialSet_open (G : LiftedImplicitGraph S R B) (ρ : ℝ) : IsOpen (trialSet G ρ) :=
  G.ordinary.complex_analytic.continuousOn.isOpen_inter_preimage G.ordinary.complex_open Metric.isOpen_ball

theorem germ_mem_trialSet (G : LiftedImplicitGraph S R B) {ρ : ℝ} (ρ0 : 0 < ρ) : (fun j => (b j : ℂ)) ∈ trialSet G ρ := by
  refine ⟨G.ordinary.complex_contains, ?_⟩
  show G.ordinary.complexInput (fun j => (b j : ℂ)) ∈ Metric.ball (germPoint b u) (ρ / 16)
  rw [G.ordinary.reality b G.ordinary.real_contains, G.ordinary.real_base]
  exact Metric.mem_ball_self (by positivity)

variable {G : LiftedImplicitGraph S R B} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {C' : PacketCore G.Lift F n b}

/-- The radius of a label of a member: its kept items fit every old core in the ball. -/
def labelRadius (old : Fin v → FrameAtom Ko) (kept : KeptItems m v) (e : Fin v) (y : Bool × PacketLabel m) : ℝ :=
  fitRadius (fun x => (old x).core) fun x => kept.label e x y

/-- The radius of a use of a member: its kept items fit every old core in the ball. -/
def useRadius (old : Fin v → FrameAtom Ko) (kept : KeptItems m v) (e : Fin v) (w : PacketDomainUse m) : ℝ :=
  fitRadius (fun x => (old x).core) fun x => kept.use e x w

/-- The radius of a transition of a member: its kept items fit every old core in the ball. -/
def transitionRadius (old : Fin v → FrameAtom Ko) (kept : KeptItems m v) (e : Fin v) (t : TransitionRequest m) : ℝ :=
  fitRadius (fun x => (old x).core) fun x => kept.transition e x t

variable (X : SolvedMembers G old C') (kept : KeptItems m v)

/-- The radii listed for a transition of a member: up to the integer ceiling of its budget, at each integer budget, those of its kept
items and of the kept items of the uses of its children in the solved core. -/
def transitionRadii (e : Fin v) (t : TransitionRequest m) : List ℝ :=
  (List.range (⌈t.budget⌉₊ + 1)).flatMap fun (i : ℕ) =>
    transitionRadius old kept e { t with budget := (i : ℝ) } ::
      (childUses (X.core e) { t with budget := (i : ℝ) }).map (useRadius old kept e)

variable {X kept}

theorem transitionRadii_pos {e : Fin v} {t : TransitionRequest m} {ρ : ℝ} (h : ρ ∈ transitionRadii X kept e t) : 0 < ρ := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · exact fitRadius_pos _ _
  · obtain ⟨w, -, rfl⟩ := List.mem_map.mp h
    exact fitRadius_pos _ _

theorem transitionRadii_budget {e : Fin v} {t : TransitionRequest m} {B : ℝ} (le : t.budget ≤ B) {ρ : ℝ}
    (h : ρ ∈ transitionRadii X kept e t) : ρ ∈ transitionRadii X kept e { t with budget := B } := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr ((List.mem_range.mp hi).trans_le
    (Nat.add_le_add_right (Nat.ceil_mono le) 1)), h⟩

theorem transitionRadius_mem (e : Fin v) (t : TransitionRequest m) :
    transitionRadius old kept e { t with budget := (⌈t.budget⌉₊ : ℝ) } ∈ transitionRadii X kept e t :=
  List.mem_flatMap.mpr ⟨⌈t.budget⌉₊, List.mem_range.mpr (Nat.lt_succ_self _), List.mem_cons.mpr (Or.inl rfl)⟩

theorem useRadius_mem {e : Fin v} {t : TransitionRequest m} {w : PacketDomainUse m} (h : w ∈ childUses (X.core e) t) :
    useRadius old kept e w ∈ transitionRadii X kept e t :=
  List.mem_flatMap.mpr ⟨⌈t.budget⌉₊, List.mem_range.mpr (Nat.lt_succ_self _), List.mem_cons.mpr (Or.inr
    (List.mem_map.mpr ⟨w, childUses_budget (Nat.le_ceil _) h, rfl⟩))⟩

variable (X kept)

/-- The ordinary domains listed for the items of the solved members: the points whose image on the graph lies well inside the old
domains of their kept items; for a transition also of the kept items of the uses of its children, up to the integer ceiling of its
budget. A transition also lists the domains of the coefficients of the terminal background children it may use below its budget, and a
use on a background node the domain of the coefficient of its terminal label, in their own background atlases.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,141–158`. -/
def solvedLists : Fin v → ItemDomainLists m n b := fun e =>
  { transition := fun t => (transitionRadii X kept e t).map (trialSet G) ++ backgroundChildDomains (X.core e) t
    label := fun y => [trialSet G (labelRadius old kept e y)]
    use := fun w => trialSet G (useRadius old kept e w) :: backgroundUseDomains (X.core e) w
    transition_nhds := fun t U h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp h
        exact (trialSet_open G ρ).mem_nhds (germ_mem_trialSet G (transitionRadii_pos hρ))
      · exact backgroundDomain_nhds (exists_of_mem_backgroundChildDomains h)
    label_nhds := fun y U h => by
      rw [List.mem_singleton] at h
      subst h
      exact (trialSet_open G _).mem_nhds (germ_mem_trialSet G (fitRadius_pos _ _))
    use_nhds := fun w U h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact (trialSet_open G _).mem_nhds (germ_mem_trialSet G (fitRadius_pos _ _))
      · exact backgroundDomain_nhds (exists_of_mem_backgroundUseDomains h)
    transition_budget := fun t B U le h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp h
        exact List.mem_append_left _ (List.mem_map.mpr ⟨ρ, transitionRadii_budget le hρ, rfl⟩)
      · exact List.mem_append_right _ (backgroundChildDomains_budget le h)
    transition_open := fun t U h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp h
        exact trialSet_open G ρ
      · exact backgroundDomain_open (exists_of_mem_backgroundChildDomains h)
    label_open := fun y U h => by
      rw [List.mem_singleton] at h
      subst h
      exact trialSet_open G _
    use_open := fun w U h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact trialSet_open G _
      · exact backgroundDomain_open (exists_of_mem_backgroundUseDomains h) }

theorem solvedLists_label (e : Fin v) (y : Bool × PacketLabel m) :
    (X.atom (solvedLists X kept) e).core.labelDomains y =
      trialSet G (labelRadius old kept e y) :: labelBandDomains (solvedLists X kept e).use y := rfl

theorem solvedLists_use (e : Fin v) (w : PacketDomainUse m) :
    (X.atom (solvedLists X kept) e).core.useDomains w =
      trialSet G (useRadius old kept e w) :: backgroundUseDomains (X.core e) w := rfl

theorem solvedLists_transition (e : Fin v) (t : TransitionRequest m) :
    (X.atom (solvedLists X kept) e).core.transitionDomains t =
      (transitionRadii X kept e t).map (trialSet G) ++ backgroundChildDomains (X.core e) t := rfl

theorem atom_childUses (lists : Fin v → ItemDomainLists m n b) (e : Fin v) (t : TransitionRequest m) :
    childUses (X.atom lists e).core t = childUses (X.core e) t := rfl

/-- The domains listed for a transition contain those listed for the uses of its children. -/
theorem solvedLists_listed (e : Fin v) (t : TransitionRequest m) (w : PacketDomainUse m)
    (h : w ∈ childUses (X.atom (solvedLists X kept) e).core t) (U : Set (ComplexSpace n))
    (hU : U ∈ (X.atom (solvedLists X kept) e).core.useDomains w) :
    U ∈ (X.atom (solvedLists X kept) e).core.transitionDomains t := by
  classical
  rw [solvedLists_use] at hU
  rw [solvedLists_transition]
  rw [atom_childUses] at h
  rcases List.mem_cons.mp hU with rfl | hU
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, useRadius_mem h, rfl⟩)
  · refine List.mem_append_right _ ?_
    obtain ⟨l', -, hU⟩ := List.mem_flatMap.mp hU
    split_ifs at hU with hl
    · rw [List.mem_singleton] at hU
      subst hU
      rcases childUses_cases h with ⟨a, -, -, rfl⟩ | ⟨l, sign, j, a, -, ha, lt, rfl⟩
      · exact absurd hl.1 (by simp [mainChildUse])
      · have hl' : l = l' := Option.some_injective _ hl.1
        have ha' : a ∈ ((X.core e).backgroundAtlas l').tree.children sign j 0 := by rw [← hl']; exact ha
        have hj : j.val + 1 = m := congrArg Fin.val hl.2
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l', List.mem_finRange l', List.mem_flatMap.mpr ⟨sign, ?_,
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
        · cases sign <;> simp
        · rw [dif_pos hj]
          exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨ha', lt⟩), rfl⟩
    · exact (List.not_mem_nil hU).elim

/-- The domains listed for a transition contain its background domains. -/
theorem solvedLists_background_transition (e : Fin v) (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (h : U ∈ backgroundChildDomains (X.atom (solvedLists X kept) e).core t) :
    U ∈ (X.atom (solvedLists X kept) e).core.transitionDomains t := by
  rw [solvedLists_transition]
  exact List.mem_append_right _ h

/-- The domains listed for a use contain its background domains. -/
theorem solvedLists_background_use (e : Fin v) (w : PacketDomainUse m) (U : Set (ComplexSpace n))
    (h : U ∈ backgroundUseDomains (X.atom (solvedLists X kept) e).core w) :
    U ∈ (X.atom (solvedLists X kept) e).core.useDomains w := by
  rw [solvedLists_use]
  exact List.mem_cons_of_mem _ h

/-- The fitted room of a solved member lies in the coefficient domains of its requested terminal background labels. -/
theorem solvedLists_background_fits (e : Fin v) (c Wi : PacketRequest m n k b)
    (fit : OrdinaryRoomFits (X.atom (solvedLists X kept) e).core (PacketRequest.empty c.ordinary)
      { c.withItems Wi with ordinaryDomainRequirements := [] }) :
    BackgroundRoomFits (X.atom (solvedLists X kept) e).core (PacketRequest.empty c.ordinary) (c.withItems Wi) :=
  backgroundRoomFits_of_fits fit rfl rfl (solvedLists_background_transition X kept e)
    (solvedLists_background_use X kept e) (fun _ old => (List.not_mem_nil old).elim)

end Lists

/-! ### The later answers -/

section Main

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- Finite planning on the actual root choice of the solved list.
The old answer still belongs to the original input list.
Source: `04-calculus.tex:34–77,95–109,141–158,223–241`.
-/
structure RootSolvedAnswerPlan (central : Bool) (near : Set (ComplexSpace n)) (kept : KeptItems m v) where
  old : A₀.Answer
  on : A₀.On old univ
  working : ListRequest m n k v b
  part : Set (Fin v)
  closed : ∀ e ∈ part, ClosedItems ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (working.items e)
  ordinary : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ working.controls.ordinary.larger →
    t ∈ ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core.ordinaryDomain
  fits : ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core
    (PacketRequest.empty working.controls.ordinary) { working.member e with ordinaryDomainRequirements := [] }
  roomIn : ∀ e ∈ part, RoomInRequirements (working.member e)
  side : ℝ
  jets : ℕ
  follows : FollowsControls G near (A₀.working old).controls side jets working.controls
  joins : (A₀.working old).controls.retainedJoins = working.controls.retainedJoins
  asked : ∀ x I, kept.Asked working.items part x I → I.In ((A₀.working old).items x)

/-- The solved plan records only the old controls and membership.
It works with an old answer at its prepared cut. -/
structure RootSolvedAnswerPlanFor {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (central : Bool) (near : Set (ComplexSpace n)) (kept : KeptItems m v) where
  old : OldAnswer
  on : oldOn old univ
  working : ListRequest m n k v b
  part : Set (Fin v)
  closed : ∀ e ∈ part, ClosedItems ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (working.items e)
  ordinary : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ working.controls.ordinary.larger →
    t ∈ ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core.ordinaryDomain
  fits : ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core
    (PacketRequest.empty working.controls.ordinary) { working.member e with ordinaryDomainRequirements := [] }
  roomIn : ∀ e ∈ part, RoomInRequirements (working.member e)
  side : ℝ
  jets : ℕ
  follows : FollowsControls G near (oldWorking old).controls side jets working.controls
  joins : (oldWorking old).controls.retainedJoins = working.controls.retainedJoins
  asked : ∀ x I, kept.Asked working.items part x I → I.In ((oldWorking old).items x)

/-- The selected old controls carried by the ordinary solved plan. -/
def RootSolvedAnswerPlan.forControls {central : Bool} {near : Set (ComplexSpace n)} {kept : KeptItems m v}
    (a : RootSolvedAnswerPlan A₀ X central near kept) :
    RootSolvedAnswerPlanFor X A₀.working A₀.On central near kept :=
  ⟨a.old, a.on, a.working, a.part, a.closed, a.ordinary, a.fits, a.roomIn,
    a.side, a.jets, a.follows, a.joins, a.asked⟩

/-- A later selected solve asks the original old members, then forms
the kept cuts and rooms of the actual solved root choice. The selected reply may
shrink its ordinary room to fit its trial preparation. It preserves the
caller's room when it fits the later demands.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77`. -/
theorem solved_laterAt_rootClock_for_oldControls {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (central : Bool) {near : Set (ComplexSpace n)} {kept : KeptItems m v}
    {Answer : Type} (planOf : Answer → RootSolvedAnswerPlanFor X oldWorking oldOn central near kept)
    (a : RootSolvedAnswerPlanFor X oldWorking oldOn central near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ P, items e = closeChildren ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (R.items e))
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items P x (need x))
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (readOrder : OldAnswer → ℕ)
    (Bnd : OldAnswer → ℕ) (chosen : OldAnswer → Prop)
    (pay : ∀ a₀ : OldAnswer, chosen a₀ → oldOn a₀ univ → Contains (oldWorking a₀) need univ level powers →
        (oldWorking a₀).controls.jetOrder ≤ Bnd a₀ → (oldWorking a₀).controls.taylorOrder ≤ Bnd a₀ →
        (oldWorking a₀).controls.safeIntervalLength ≤ 1 →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (oldWorking a₀).controls side (readOrder a₀) c →
          c.backstep + reserve < (oldWorking a₀).controls.backstep →
          ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core
            ((a.working.member e).withRoom R.controls.ordinary) (R.member e)) →
            c.ordinary = R.controls.ordinary) →
          ∀ (closed : ∀ e ∈ P, ClosedItems ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (items e))
            (_ : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
              t ∈ ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core.ordinaryDomain)
            (_ : ∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ P, RoomInRequirements (c.withItems (items e))) (_ : oldOn a₀ univ)
            (_ : (oldWorking a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items P x I → I.In ((oldWorking a₀).items x)),
          ∃ (result : Answer) (fitted : OrdinaryRoom n b), (planOf result).old = a₀ ∧
            (planOf result).working = ⟨c.withRoom fitted, items⟩ ∧ (planOf result).part = P ∧
            fitted.smaller ⊆ c.ordinary.smaller ∧ fitted.larger ⊆ c.ordinary.larger ∧
            ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) → fitted = c.ordinary))
    (oldLater : ∀ R₀ : ListRequest m (n + q) k v (Fin.append b u), R₀.controls.retainedJoins = R.controls.retainedJoins →
      (∀ x, R₀.items x = joinDemands (need x) (joinDemands
        { PacketRequest.empty (oldWorking a.old).controls.ordinary with
          labels := kept.askedLabels items P x
          domainUses := kept.askedUses items P x
          transitions := kept.askedTransitions items P x
          ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
        ((oldWorking a.old).items x))) →
      R₀.controls.jetOrder ≤ max (oldWorking a.old).controls.jetOrder level →
      R₀.controls.taylorOrder ≤ max (oldWorking a.old).controls.taylorOrder level →
      (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((oldWorking a.old).member x) (R₀.member x)) →
      ∃ a₀' : OldAnswer, chosen a₀' ∧ oldOn a₀' univ ∧
        (∀ x ∈ (univ : Set (Fin v)), PaysFiniteRequest (R₀.member x) ((oldWorking a₀').member x) ∧
          LaterRequestExtension ((oldWorking a.old).member x) ((oldWorking a₀').member x)) ∧
        (oldWorking a₀').controls.retainedJoins = R₀.controls.retainedJoins ∧
        ((∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((oldWorking a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x)) →
          R₀.controls.ordinary.larger ⊆ (oldWorking a₀').controls.ordinary.larger ∧
          ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((oldWorking a.old).member x).withRoom R₀.controls.ordinary) ((oldWorking a₀').member x)) ∧
        (oldWorking a₀').controls.jetOrder ≤ Bnd a₀' ∧ (oldWorking a₀').controls.taylorOrder ≤ Bnd a₀') :
    ∃ a' : Answer, P ⊆ (planOf a').part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((planOf a').working.member e) ∧
        LaterRequestExtension (a.working.member e) ((planOf a').working.member e)) ∧
      (planOf a').working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ (planOf a').working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          ((planOf a').working.member e)) ∧
      ∃ a₀ : OldAnswer, (planOf a').working.controls.jetOrder ≤ max R.controls.jetOrder (readOrder a₀) ∧
        (planOf a').working.controls.taylorOrder ≤ max R.controls.taylorOrder (readOrder a₀) ∧
        (planOf a').working.controls.backstep = R.controls.backstep ∧
        R.controls.backstep + reserve < (oldWorking (planOf a').old).controls.backstep ∧
        (oldWorking (planOf a').old).controls.safeIntervalLength ≤ 1 := by
  classical
  let Y := X.withOperandRoot central
  let lists := solvedLists Y kept
  let L : Fin v → PacketCore G.Lift F n b := fun e => (Y.atom lists e).core
  obtain ⟨e₀, he₀⟩ := nonempty
  have laterW : ∀ e ∈ P, LaterControls a.working.controls R.controls ∧
      LaterDemands a.working.controls.retainedJoins (a.working.items e) (R.items e) := fun e he => later_withItems.mp (later e he)
  have paysAR : PaysControls a.working.controls R.controls := (laterW e₀ he₀).1.toPaysControls
  -- the new room
  have fitted : ∃ Ωc : OrdinaryRoom n b, Ωc.smaller ⊆ R.controls.ordinary.smaller ∧ Ωc.larger ⊆ R.controls.ordinary.larger ∧
      (∀ e ∈ P, FitsAll (L e) Ωc (items e)) ∧
      (∀ e ∈ P, ∀ A ∈ (R.items e).ordinaryDomainRequirements, A ∉ (a.working.items e).ordinaryDomainRequirements →
        A ∈ 𝓝 (fun j => (b j : ℂ)) → closure Ωc.larger ⊆ A) ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e) ((a.working.member e).withRoom R.controls.ordinary) (R.member e)) →
        Ωc = R.controls.ordinary) := by
    by_cases fitsR : ∀ e ∈ P, OrdinaryRoomFits (L e) ((a.working.member e).withRoom R.controls.ordinary) (R.member e)
    · refine ⟨R.controls.ordinary, subset_rfl, subset_rfl, fun e he => ?_, fun e he A hA fresh _ => (fitsR e he).2.1 A hA fresh,
        fun _ => rfl⟩
      rw [agree e he]
      have closedA := a.closed e (on he)
      have h := fitsAll_closeChildren (K := L e) (O := a.working.member e) (a.fits e (on he))
        ⟨closedA.main, closedA.background⟩ (refines_iff.mp (later e he).1).2 (closure_mono paysAR.controls.larger) (fitsR e he)
        (fun t w hw U hU => solvedLists_listed Y kept e t w hw U hU)
      exact h.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
    · let Q : PacketRequest m n k b :=
        { R.controls with ordinaryDomainRequirements := (List.finRange v).flatMap fun e => (R.items e).ordinaryDomainRequirements }
      obtain ⟨small, s₀, l₀, in₀⟩ := exists_roomInRequirements Q R.controls.ordinary
      obtain ⟨Ωc, s, l, fit⟩ := exists_room_fitting
        (((List.finRange v).filter fun e => decide (e ∈ P)).map fun e => (L e, items e)) small
      exact ⟨Ωc, s.trans s₀, l.trans l₀, fun e he => fit _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e,
        decide_eq_true he⟩, rfl⟩), fun e he A hA _ hN => (closure_mono l).trans (in₀ A (List.mem_flatMap.mpr ⟨e,
        List.mem_finRange e, hA⟩) hN), fun h => (fitsR h).elim⟩
  obtain ⟨Ωc, sΩ, lΩ, fitΩ, namedΩ, keep⟩ := fitted
  obtain ⟨r_a, ra0, ball_a, trial_a⟩ := a.follows.room
  have inA : closure Ωc.larger ⊆ closure a.working.controls.ordinary.larger := closure_mono (lΩ.trans paysAR.controls.larger)
  -- the radii of the items of the later request
  let itemRadii (e : Fin v) : List ℝ :=
    ((R.items e).labels.toList.map (labelRadius old kept e)) ++ ((R.items e).domainUses.map (useRadius old kept e)) ++
      (R.items e).transitions.flatMap (transitionRadii Y kept e)
  let radii : List ℝ := ((List.finRange v).filter fun e => decide (e ∈ P)).flatMap itemRadii
  have radii_mem : ∀ e ∈ P, ∀ ρ ∈ itemRadii e, ρ ∈ radii := fun e he ρ hρ =>
    List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩, hρ⟩
  have radii_of : ∀ ρ ∈ radii, ∃ e ∈ P, ρ ∈ itemRadii e := fun ρ hρ => by
    obtain ⟨e, he, hρ⟩ := List.mem_flatMap.mp hρ
    exact ⟨e, of_decide_eq_true (List.mem_filter.mp he).2, hρ⟩
  have listedFit : ∀ e ∈ P, ∀ ρ ∈ itemRadii e, closure Ωc.larger ⊆ trialSet G ρ := by
    intro e he ρ hρ
    have fit := fitΩ e he
    rw [agree e he] at fit
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hρ
        exact fit.2.2 _ (Or.inr (Or.inl ⟨y, Finset.mem_toList.mp hy, Finset.notMem_empty _, List.mem_cons_self ..⟩))
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hρ
        exact fit.2.2 _ (Or.inr (Or.inr ⟨w, List.mem_append_left _ hw, List.not_mem_nil, List.mem_cons_self ..⟩))
    · obtain ⟨t, ht, hρ⟩ := List.mem_flatMap.mp hρ
      exact fit.2.2 _ (Or.inl ⟨t, ht, List.not_mem_nil, List.mem_append_left _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)⟩)
  have radii_pos : ∀ ρ ∈ radii, 0 < ρ := fun ρ hρ => by
    obtain ⟨e, -, hρ⟩ := radii_of ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hρ
        exact fitRadius_pos _ _
      · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hρ
        exact fitRadius_pos _ _
    · obtain ⟨t, -, hρ⟩ := List.mem_flatMap.mp hρ
      exact transitionRadii_pos hρ
  let r' : ℝ := leastOf r_a (radii.map (· / 16))
  have r'0 : 0 < r' := leastOf_pos ra0 fun x hx => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    have := radii_pos ρ hρ
    positivity
  have r'_le : r' ≤ r_a := leastOf_le_self _ _
  have r'_radius : ∀ ρ ∈ radii, 16 * r' ≤ ρ := fun ρ hρ => by
    have := leastOf_le (r := r_a) (List.mem_map.mpr ⟨ρ, hρ, rfl⟩ : ρ / 16 ∈ radii.map (· / 16))
    show 16 * leastOf r_a (radii.map (· / 16)) ≤ ρ
    linarith
  have inside : ∀ z ∈ closure Ωc.larger, z ∈ G.ordinary.complexDomain ∧
      G.ordinary.complexInput z ∈ Metric.ball (germPoint b u) r' := fun z hz => by
    refine ⟨(trial_a z (inA hz)).1, ?_⟩
    show _ ∈ Metric.ball _ (leastOf r_a (radii.map (· / 16)))
    rcases leastOf_mem r_a (radii.map (· / 16)) with h | h
    · rw [h]
      exact (trial_a z (inA hz)).2
    · obtain ⟨ρ, hρ, hρ'⟩ := List.mem_map.mp h
      rw [← hρ']
      obtain ⟨e, he, hρe⟩ := radii_of ρ hρ
      exact (listedFit e he ρ hρe hz).2
  -- the old demand of the new items
  -- the old request
  let O := (oldWorking a.old).controls
  let OI := (oldWorking a.old).items
  have joinsEq : O.retainedJoins = a.working.controls.retainedJoins := a.joins
  have joinsA : ∀ j ∈ O.retainedJoins, j ∈ R.controls.retainedJoins := fun j hj =>
    paysAR.controls.joins (by rw [← joinsEq]; exact hj)
  let askedReq (x : Fin v) : PacketRequest m (n + q) k (Fin.append b u) :=
    { PacketRequest.empty O.ordinary with
      labels := kept.askedLabels items P x
      domainUses := kept.askedUses items P x
      transitions := kept.askedTransitions items P x
      ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
  let room₀ : OrdinaryRoom (n + q) (Fin.append b u) := cutRoom O.ordinary r'0
  let c₀ : PacketRequest m (n + q) k (Fin.append b u) :=
    { O with
      retainedJoins := R.controls.retainedJoins
      minimumSideWeight := max O.minimumSideWeight (level : ℝ)
      minimumSideWeight_positive := lt_max_of_lt_left O.minimumSideWeight_positive
      jetOrder := max O.jetOrder level
      taylorOrder := max O.taylorOrder level
      backstep := max O.backstep (R.controls.backstep + reserve + 1)
      backstep_positive := lt_max_of_lt_left O.backstep_positive
      angularBufferPowers := O.angularBufferPowers ++ powers
      safeIntervalLength := min (min 1 O.safeIntervalLength) (R.controls.safeIntervalLength / 3)
      safeIntervalLength_positive := lt_min (lt_min one_pos O.safeIntervalLength_positive)
        (by have := R.controls.safeIntervalLength_positive; positivity)
      collarWindowConstant := max O.collarWindowConstant R.controls.collarWindowConstant
      collarWindowConstant_positive := lt_max_of_lt_left O.collarWindowConstant_positive
      ordinary := room₀ }
  let R₀ : ListRequest m (n + q) k v (Fin.append b u) := ⟨c₀, fun x => joinDemands (need x) (joinDemands (askedReq x) (OI x))⟩
  -- kept transitions at the selected joins are old
  have keptJoined : ∀ x I, kept.Asked items P x I → ∀ t ∈ I.transitions, t.band ∈ O.retainedJoins → t ∈ (OI x).transitions := by
    intro x I hI
    match hI with
    | .base => exact fun t ht _ => (a.asked x _ .base).transitions t ht
    | .transition (e := e) (t := t₀) he ht₀ =>
      rw [agree e he] at ht₀
      intro t ht hband
      by_cases old₀ : t₀ ∈ (a.working.items e).transitions
      · exact (a.asked x _ (.transition (on he) old₀)).transitions t ht
      · exfalso
        apply old₀
        have hb : t.band = t₀.band := kept.band e x t₀ t ht
        have held : t₀.band ∈ a.working.controls.retainedJoins := by
          rw [← joinsEq, ← hb]
          exact hband
        exact (laterW e he).2.joined t₀ ht₀ held
    | .label he hy =>
      intro t ht _
      rw [kept.label_free] at ht
      exact (List.not_mem_nil ht).elim
    | .use he hy =>
      intro t ht _
      rw [kept.use_free] at ht
      exact (List.not_mem_nil ht).elim
  -- kept items are old or fit a ball of a listed radius
  have covered : ∀ x I, kept.Asked items P x I → I.In (OI x) ∨ ∃ ρ, 16 * r' ≤ ρ ∧ (∀ ρ' ∈ I.radii, ρ ≤ ρ') ∧
      ∀ room : OrdinaryRoom (n + q) (Fin.append b u), closure room.larger ⊆ Metric.ball (germPoint b u) ρ →
        FitsAll (old x).core room (I.request room) := by
    intro x I hI
    match hI with
    | .base => exact Or.inl (a.asked x _ .base)
    | .transition (e := e) (t := t₀) he ht₀ =>
      rw [agree e he] at ht₀
      refine Or.inr ⟨transitionRadius old kept e { t₀ with budget := (⌈t₀.budget⌉₊ : ℝ) },
        r'_radius _ (radii_mem e he _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t₀, ht₀, transitionRadius_mem e t₀⟩))),
        fun ρ' hρ' => ?_, fun room h => ?_⟩
      · rw [kept.transition_ceil e x t₀] at hρ'
        exact fitRadius_le (fun x => (old x).core) (fun x => kept.transition e x { t₀ with budget := (⌈t₀.budget⌉₊ : ℝ) }) x hρ'
      · rw [kept.transition_ceil e x t₀]
        exact fits_of_fitRadius (I := fun x => kept.transition e x { t₀ with budget := (⌈t₀.budget⌉₊ : ℝ) }) h x
    | .label (e := e) (y := y) he hy =>
      rw [agree e he] at hy
      exact Or.inr ⟨labelRadius old kept e y, r'_radius _ (radii_mem e he _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩)))),
        fun ρ' hρ' => fitRadius_le (fun x => (old x).core) (fun x => kept.label e x y) x hρ',
        fun room h => fits_of_fitRadius (I := fun x => kept.label e x y) h x⟩
    | .use (e := e) (y := w) he hw =>
      rw [agree e he] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact Or.inr ⟨useRadius old kept e w, r'_radius _ (radii_mem e he _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨w, hw, rfl⟩)))), fun ρ' hρ' => fitRadius_le (fun x => (old x).core) (fun x => kept.use e x w) x hρ',
          fun room h => fits_of_fitRadius (I := fun x => kept.use e x w) h x⟩
      · obtain ⟨t₀, ht₀, hw⟩ := List.mem_flatMap.mp hw
        exact Or.inr ⟨useRadius old kept e w, r'_radius _ (radii_mem e he _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t₀, ht₀, useRadius_mem hw⟩))), fun ρ' hρ' => fitRadius_le (fun x => (old x).core)
          (fun x => kept.use e x w) x hρ', fun room h => fits_of_fitRadius (I := fun x => kept.use e x w) h x⟩
  -- the old request is later than the old answer
  have laterOld : ∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((oldWorking a.old).member x) (R₀.member x) := by
    intro x _
    refine later_withItems.mpr ⟨⟨⟨⟨fun j hj => joinsA j hj, le_max_left _ _, fun j => le_rfl, le_max_left _ _, le_max_left _ _,
      le_max_left _ _, inter_subset_left, inter_subset_left⟩, fun p hp => List.mem_append_left _ hp,
      (min_le_left _ _).trans (min_le_right _ _), le_max_left _ _⟩, fun j _ => le_rfl⟩, ⟨?_, ?_, ?_⟩⟩
    · exact (demands_join_right (askedReq x) (OI x)).trans (demands_join_right (need x) _)
    · intro r hr fresh
      exfalso
      rcases Finset.mem_union.mp hr with hr | hr
      · rcases Finset.mem_union.mp hr with hr | hr
        · exact fresh hr
        · exact Finset.notMem_empty _ hr
      · rw [(holds x).normalizations] at hr
        exact Finset.notMem_empty _ hr
    · intro t ht hband
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact ht
        · obtain ⟨I, hI, ht'⟩ := KeptItems.mem_askedTransitions ht
          exact keptJoined x I hI t ht' hband
      · obtain ⟨I, hI, ht'⟩ := (holds x).transitions t ht
        exact keptJoined x I hI t ht' hband
  -- the room of the old request fits it
  have closeRoom : closure room₀.larger ⊆ Metric.ball (germPoint b u) (16 * r') := closure_cutRoom O.ordinary r'0
  have fitsOld : ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
      (((oldWorking a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x) := by
    intro x _
    have ball (ρ : ℝ) (hρ : 16 * r' ≤ ρ) : closure room₀.larger ⊆ Metric.ball (germPoint b u) ρ :=
      closeRoom.trans (Metric.ball_subset_ball hρ)
    refine fits_of_cover (fun y hy fresh => ?_) (fun y hy fresh => ?_) (fun t ht fresh => ?_) (fun A hA fresh => ?_)
    · have hI : ∃ I, kept.Asked items P x I ∧ y ∈ I.labels := by
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact (fresh hy).elim
          · exact KeptItems.mem_askedLabels hy
        · exact (holds x).labels y hy
      obtain ⟨I, hI, hyI⟩ := hI
      rcases covered x I hI with old' | ⟨ρ, hρ, -, fit⟩
      · exact (fresh (old'.labels hyI)).elim
      · exact ⟨room₀, I.request room₀, fit room₀ (ball ρ hρ), subset_rfl, hyI⟩
    · have hI : ∃ I, kept.Asked items P x I ∧ y ∈ I.uses := by
        rcases List.mem_append.mp hy with hy | hy
        · rcases List.mem_append.mp hy with hy | hy
          · exact (fresh hy).elim
          · exact KeptItems.mem_askedUses hy
        · exact (holds x).uses y hy
      obtain ⟨I, hI, hyI⟩ := hI
      rcases covered x I hI with old' | ⟨ρ, hρ, -, fit⟩
      · exact (fresh (old'.uses y hyI)).elim
      · exact ⟨room₀, I.request room₀, fit room₀ (ball ρ hρ), subset_rfl, hyI⟩
    · have hI : ∃ I, kept.Asked items P x I ∧ t ∈ I.transitions := by
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact (fresh ht).elim
          · exact KeptItems.mem_askedTransitions ht
        · exact (holds x).transitions t ht
      obtain ⟨I, hI, htI⟩ := hI
      rcases covered x I hI with old' | ⟨ρ, hρ, -, fit⟩
      · exact (fresh (old'.transitions t htI)).elim
      · exact ⟨room₀, I.request room₀, fit room₀ (ball ρ hρ), subset_rfl, htI⟩
    · have named : ∀ I, kept.Asked items P x I → ∀ ρ ∈ I.radii, Metric.ball (germPoint b u) ρ ∉
          ((oldWorking a.old).member x).ordinaryDomainRequirements → closure room₀.larger ⊆ Metric.ball (germPoint b u) ρ := by
        intro I hI ρ hρ fresh'
        rcases covered x I hI with old' | ⟨ρ', hρ', le, -⟩
        · exact (fresh' (old'.radii ρ hρ)).elim
        · exact (ball ρ' hρ').trans (Metric.ball_subset_ball (le ρ hρ))
      rcases List.mem_append.mp hA with hA | hA
      · rcases List.mem_append.mp hA with hA | hA
        · exact (fresh hA).elim
        · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hA
          obtain ⟨I, hI, hρI⟩ := KeptItems.mem_askedRadii hρ
          exact named I hI ρ hρI fresh
      · obtain ⟨I, hI, ρ, hρI, rfl⟩ := (holds x).requirements A hA
        exact named I hI ρ hρI fresh
  -- the later old answer
  obtain ⟨a₀', chosen₀, on', pays', joins', kept', boundJ, boundT⟩ := oldLater R₀ rfl (fun x => rfl) le_rfl le_rfl laterOld
  have room' : room₀.larger ⊆ (oldWorking a₀').controls.ordinary.larger := (kept' fitsOld).1
  let O' := (oldWorking a₀').controls
  have paysC : PaysControls c₀ O' := (pays_iff.mp (pays' e₀ (mem_univ e₀)).1).1.of_withItems
  have laterC' : LaterControls O O' := (later_withItems.mp (pays' e₀ (mem_univ e₀)).2).1
  have demands' (x : Fin v) : DemandsIn (R₀.items x) ((oldWorking a₀').items x) :=
    demands_withItems.mp (pays_iff.mp (pays' x (mem_univ x)).1).2
  have contains' : Contains (oldWorking a₀') need univ level powers :=
    ⟨fun x _ => (demands_join_left (need x) _).trans (demands' x), (le_max_right _ _).trans paysC.controls.side,
      (le_max_right _ _).trans paysC.controls.jet, (le_max_right _ _).trans paysC.controls.taylor,
      fun p hp => paysC.buffers p (List.mem_append_right _ hp)⟩
  have safeOld : O'.safeIntervalLength ≤ 1 :=
    (paysC.safe.trans (min_le_left _ _)).trans (min_le_left _ _)
  let jets := readOrder a₀'
  obtain ⟨side, answer⟩ := pay a₀' chosen₀ on' contains' boundJ boundT safeOld
  -- the new controls
  let c : PacketRequest m n k b :=
    { R.controls with
      ordinary := Ωc
      minimumSideWeight := max R.controls.minimumSideWeight side
      minimumSideWeight_positive := lt_max_of_lt_left R.controls.minimumSideWeight_positive
      maximumJoinEpsilon := fun j => if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
        else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)
      maximumJoinEpsilon_positive := fun j => by
        split_ifs
        · exact R.controls.maximumJoinEpsilon_positive j
        · exact lt_min (R.controls.maximumJoinEpsilon_positive j) (by have := O'.maximumJoinEpsilon_positive j; positivity)
      jetOrder := max R.controls.jetOrder jets
      taylorOrder := max R.controls.taylorOrder jets
      collarWindowConstant := O'.collarWindowConstant
      collarWindowConstant_positive := O'.collarWindowConstant_positive }
  have angle : ∀ j, c.maximumJoinEpsilon j ≤ R.controls.maximumJoinEpsilon j := fun j => by
    show (if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
      else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)) ≤ R.controls.maximumJoinEpsilon j
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have follows : FollowsControls G near O' side jets c :=
    { side_le := le_max_right _ _
      ceilings := fun j => by
        show 4 * (if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
          else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)) ≤ O'.maximumJoinEpsilon j
        split_ifs with hj
        · have h1 := paysAR.controls.angle j
          have h2 := a.follows.ceilings j
          have h3 := laterC'.ceilings j (by rw [joinsEq]; exact hj)
          linarith
        · have := min_le_right (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)
          linarith
      jets_le := le_max_right _ _
      taylor_le := le_max_right _ _
      backstep_lt := by
        show R.controls.backstep < O'.backstep
        have h1 := paysC.controls.backstep
        have h2 : R.controls.backstep + reserve + 1 ≤ c₀.backstep := le_max_right _ _
        linarith [nonnegative]
      close := inA.trans a.follows.close
      room := ⟨r', r'0, (closedBall_cutRoom r'0 ((Metric.closedBall_subset_closedBall (by linarith)).trans
        ball_a)).trans room', inside⟩
      safe := by
        show 3 * O'.safeIntervalLength ≤ R.controls.safeIntervalLength
        have h1 := paysC.safe
        have h2 : c₀.safeIntervalLength ≤ R.controls.safeIntervalLength / 3 := min_le_right _ _
        linarith
      collar := rfl }
  have closedN : ∀ e ∈ P, ClosedItems (Y.atom lists e).core (items e) := fun e he => by
    rw [agree e he]
    exact closeChildren_closed (L e) (R.items e)
  have ordinaryN : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
      t ∈ (Y.atom lists e).core.ordinaryDomain := fun e he t ht => a.ordinary e (on he) t (paysAR.controls.larger (lΩ ht))
  have fitsN : ∀ e ∈ P, OrdinaryRoomFits (Y.atom lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items e) with ordinaryDomainRequirements := [] } := fun e he =>
    (fitΩ e he).demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
  have roomInN : ∀ e ∈ P, RoomInRequirements (c.withItems (items e)) := fun e he A hA hN => by
    have hA' : A ∈ (R.items e).ordinaryDomainRequirements := by
      have h := hA
      rw [agree e he] at h
      exact h
    by_cases old' : A ∈ (a.working.items e).ordinaryDomainRequirements
    · exact inA.trans (a.roomIn e (on he) A old' hN)
    · exact namedΩ e he A hA' old' hN
  have joinsN : O'.retainedJoins = c.retainedJoins := joins'
  have askedN : ∀ x I, kept.Asked items P x I → I.In ((oldWorking a₀').items x) := fun x I hI => by
    obtain ⟨hl, hu, ht⟩ := hI.sub
    have d := demands' x
    refine ⟨fun y hy => d.labels (Finset.mem_union_left _ (Finset.mem_union_right _ (hl hy))), fun y hy => d.uses y ?_,
      fun t ht' => d.transitions t ?_, fun ρ hρ => d.named _ ?_⟩
    · exact List.mem_append_left _ (List.mem_append_right _ (hu y hy))
    · exact List.mem_append_left _ (List.mem_append_right _ (ht t ht'))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ρ, hI.sub_radii ρ hρ, rfl⟩))
  have paidClock : c.backstep + reserve < O'.backstep := by
    have paid := paysC.controls.backstep
    have reserveFits : R.controls.backstep + reserve + 1 ≤ c₀.backstep := le_max_right _ _
    change R.controls.backstep + reserve < O'.backstep
    linarith
  obtain ⟨a', fittedRoom, oldAnswer, working', part', fittedSmall, fittedLarge, fittedKeep⟩ :=
    answer c follows paidClock keep closedN ordinaryN fitsN roomInN on' joinsN askedN
  let c' := c.withRoom fittedRoom
  have keptRoom (fitsR : ∀ e ∈ P, OrdinaryRoomFits (L e)
      ((a.working.member e).withRoom R.controls.ordinary) (R.member e)) : fittedRoom = R.controls.ordinary :=
    (fittedKeep fitsR).trans (keep fitsR)
  have membersN : ∀ e, (planOf a').working.member e = c'.withItems (items e) := fun e => by rw [working']; rfl
  have paysRc : PaysControls R.controls c' :=
    ⟨⟨subset_rfl, le_max_left _ _, angle, le_max_left _ _, le_max_left _ _, le_rfl, fittedSmall.trans sΩ, fittedLarge.trans lΩ⟩, fun _ h => h, le_rfl,
      (le_max_right _ _).trans paysC.collar⟩
  refine ⟨a', part' ▸ subset_rfl, fun e he => ⟨?_, ?_⟩, ?_, fun fitsR => ⟨?_, fun e he => ?_⟩, a₀', ?_, ?_, congrArg (fun Q => Q.controls.backstep) working', ?_, ?_⟩
  · rw [membersN e, agree e he]
    exact pays_iff.mpr ⟨paysRc.withItems, demands_withItems.mpr (demands_closeChildren (L e) (R.items e))⟩
  · rw [membersN e, agree e he]
    obtain ⟨lc, ld⟩ := laterW e he
    refine later_withItems.mpr ⟨⟨lc.toPaysControls.trans paysRc, fun j hj => ?_⟩,
      ⟨ld.toDemandsIn.trans (demands_closeChildren (L e) (R.items e)), ld.new_normalizations, ld.joined⟩⟩
    show a.working.controls.maximumJoinEpsilon j ≤ (if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
      else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4))
    rw [if_pos hj]
    exact lc.ceilings j hj
  · rw [working']
    rfl
  · rw [working']
    show R.controls.ordinary.larger ⊆ fittedRoom.larger
    rw [keptRoom fitsR]
  · rw [membersN e, agree e he]
    have fit := fitΩ e he
    rw [keep fitsR, agree e he] at fit
    exact FitsAll.over (fit.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h) fun A hA fresh => (fitsR e he).2.1 A hA fresh
  · rw [working']
    exact le_rfl
  · rw [working']
    exact le_rfl
  · rw [oldAnswer]
    exact paidClock
  · rw [oldAnswer]
    exact safeOld

/-- A later selected solve asks the original old members, then forms
the kept cuts and rooms of the actual solved root choice. The selected reply may
shrink its ordinary room to fit its trial preparation. It preserves the
caller's room when it fits the later demands.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77`. -/
theorem solved_laterAt_rootClock_in_fitted_room (central : Bool) {near : Set (ComplexSpace n)} {kept : KeptItems m v}
    {Answer : Type} (planOf : Answer → RootSolvedAnswerPlan A₀ X central near kept)
    (a : RootSolvedAnswerPlan A₀ X central near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ P, items e = closeChildren ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (R.items e))
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items P x (need x))
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (readOrder : A₀.Answer → ℕ)
    (Bnd : A₀.Answer → ℕ) (chosen : A₀.Answer → Prop)
    (pay : ∀ a₀ : A₀.Answer, chosen a₀ → A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ Bnd a₀ → (A₀.working a₀).controls.taylorOrder ≤ Bnd a₀ →
        (A₀.working a₀).controls.safeIntervalLength ≤ 1 →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side (readOrder a₀) c →
          c.backstep + reserve < (A₀.working a₀).controls.backstep →
          ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core
            ((a.working.member e).withRoom R.controls.ordinary) (R.member e)) →
            c.ordinary = R.controls.ordinary) →
          ∀ (closed : ∀ e ∈ P, ClosedItems ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (items e))
            (_ : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
              t ∈ ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core.ordinaryDomain)
            (_ : ∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ P, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items P x I → I.In ((A₀.working a₀).items x)),
          ∃ (result : Answer) (fitted : OrdinaryRoom n b), (planOf result).old = a₀ ∧
            (planOf result).working = ⟨c.withRoom fitted, items⟩ ∧ (planOf result).part = P ∧
            fitted.smaller ⊆ c.ordinary.smaller ∧ fitted.larger ⊆ c.ordinary.larger ∧
            ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) → fitted = c.ordinary))
    (oldLater : ∀ R₀ : ListRequest m (n + q) k v (Fin.append b u), R₀.controls.retainedJoins = R.controls.retainedJoins →
      (∀ x, R₀.items x = joinDemands (need x) (joinDemands
        { PacketRequest.empty (A₀.working a.old).controls.ordinary with
          labels := kept.askedLabels items P x
          domainUses := kept.askedUses items P x
          transitions := kept.askedTransitions items P x
          ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
        ((A₀.working a.old).items x))) →
      R₀.controls.jetOrder ≤ max (A₀.working a.old).controls.jetOrder level →
      R₀.controls.taylorOrder ≤ max (A₀.working a.old).controls.taylorOrder level →
      (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((A₀.working a.old).member x) (R₀.member x)) →
      ∃ a₀' : A₀.Answer, chosen a₀' ∧ A₀.On a₀' univ ∧
        (∀ x ∈ (univ : Set (Fin v)), PaysFiniteRequest (R₀.member x) ((A₀.working a₀').member x) ∧
          LaterRequestExtension ((A₀.working a.old).member x) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.retainedJoins = R₀.controls.retainedJoins ∧
        ((∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x)) →
          R₀.controls.ordinary.larger ⊆ (A₀.working a₀').controls.ordinary.larger ∧
          ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.jetOrder ≤ Bnd a₀' ∧ (A₀.working a₀').controls.taylorOrder ≤ Bnd a₀') :
    ∃ a' : Answer, P ⊆ (planOf a').part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((planOf a').working.member e) ∧
        LaterRequestExtension (a.working.member e) ((planOf a').working.member e)) ∧
      (planOf a').working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ (planOf a').working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          ((planOf a').working.member e)) ∧
      ∃ a₀ : A₀.Answer, (planOf a').working.controls.jetOrder ≤ max R.controls.jetOrder (readOrder a₀) ∧
        (planOf a').working.controls.taylorOrder ≤ max R.controls.taylorOrder (readOrder a₀) ∧
        (planOf a').working.controls.backstep = R.controls.backstep ∧
        R.controls.backstep + reserve < (A₀.working (planOf a').old).controls.backstep ∧
        (A₀.working (planOf a').old).controls.safeIntervalLength ≤ 1 := by
  classical
  let Y := X.withOperandRoot central
  let lists := solvedLists Y kept
  let L : Fin v → PacketCore G.Lift F n b := fun e => (Y.atom lists e).core
  obtain ⟨e₀, he₀⟩ := nonempty
  have laterW : ∀ e ∈ P, LaterControls a.working.controls R.controls ∧
      LaterDemands a.working.controls.retainedJoins (a.working.items e) (R.items e) := fun e he => later_withItems.mp (later e he)
  have paysAR : PaysControls a.working.controls R.controls := (laterW e₀ he₀).1.toPaysControls
  -- the new room
  have fitted : ∃ Ωc : OrdinaryRoom n b, Ωc.smaller ⊆ R.controls.ordinary.smaller ∧ Ωc.larger ⊆ R.controls.ordinary.larger ∧
      (∀ e ∈ P, FitsAll (L e) Ωc (items e)) ∧
      (∀ e ∈ P, ∀ A ∈ (R.items e).ordinaryDomainRequirements, A ∉ (a.working.items e).ordinaryDomainRequirements →
        A ∈ 𝓝 (fun j => (b j : ℂ)) → closure Ωc.larger ⊆ A) ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e) ((a.working.member e).withRoom R.controls.ordinary) (R.member e)) →
        Ωc = R.controls.ordinary) := by
    by_cases fitsR : ∀ e ∈ P, OrdinaryRoomFits (L e) ((a.working.member e).withRoom R.controls.ordinary) (R.member e)
    · refine ⟨R.controls.ordinary, subset_rfl, subset_rfl, fun e he => ?_, fun e he A hA fresh _ => (fitsR e he).2.1 A hA fresh,
        fun _ => rfl⟩
      rw [agree e he]
      have closedA := a.closed e (on he)
      have h := fitsAll_closeChildren (K := L e) (O := a.working.member e) (a.fits e (on he))
        ⟨closedA.main, closedA.background⟩ (refines_iff.mp (later e he).1).2 (closure_mono paysAR.controls.larger) (fitsR e he)
        (fun t w hw U hU => solvedLists_listed Y kept e t w hw U hU)
      exact h.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
    · let Q : PacketRequest m n k b :=
        { R.controls with ordinaryDomainRequirements := (List.finRange v).flatMap fun e => (R.items e).ordinaryDomainRequirements }
      obtain ⟨small, s₀, l₀, in₀⟩ := exists_roomInRequirements Q R.controls.ordinary
      obtain ⟨Ωc, s, l, fit⟩ := exists_room_fitting
        (((List.finRange v).filter fun e => decide (e ∈ P)).map fun e => (L e, items e)) small
      exact ⟨Ωc, s.trans s₀, l.trans l₀, fun e he => fit _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e,
        decide_eq_true he⟩, rfl⟩), fun e he A hA _ hN => (closure_mono l).trans (in₀ A (List.mem_flatMap.mpr ⟨e,
        List.mem_finRange e, hA⟩) hN), fun h => (fitsR h).elim⟩
  obtain ⟨Ωc, sΩ, lΩ, fitΩ, namedΩ, keep⟩ := fitted
  obtain ⟨r_a, ra0, ball_a, trial_a⟩ := a.follows.room
  have inA : closure Ωc.larger ⊆ closure a.working.controls.ordinary.larger := closure_mono (lΩ.trans paysAR.controls.larger)
  -- the radii of the items of the later request
  let itemRadii (e : Fin v) : List ℝ :=
    ((R.items e).labels.toList.map (labelRadius old kept e)) ++ ((R.items e).domainUses.map (useRadius old kept e)) ++
      (R.items e).transitions.flatMap (transitionRadii Y kept e)
  let radii : List ℝ := ((List.finRange v).filter fun e => decide (e ∈ P)).flatMap itemRadii
  have radii_mem : ∀ e ∈ P, ∀ ρ ∈ itemRadii e, ρ ∈ radii := fun e he ρ hρ =>
    List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩, hρ⟩
  have radii_of : ∀ ρ ∈ radii, ∃ e ∈ P, ρ ∈ itemRadii e := fun ρ hρ => by
    obtain ⟨e, he, hρ⟩ := List.mem_flatMap.mp hρ
    exact ⟨e, of_decide_eq_true (List.mem_filter.mp he).2, hρ⟩
  have listedFit : ∀ e ∈ P, ∀ ρ ∈ itemRadii e, closure Ωc.larger ⊆ trialSet G ρ := by
    intro e he ρ hρ
    have fit := fitΩ e he
    rw [agree e he] at fit
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hρ
        exact fit.2.2 _ (Or.inr (Or.inl ⟨y, Finset.mem_toList.mp hy, Finset.notMem_empty _, List.mem_cons_self ..⟩))
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hρ
        exact fit.2.2 _ (Or.inr (Or.inr ⟨w, List.mem_append_left _ hw, List.not_mem_nil, List.mem_cons_self ..⟩))
    · obtain ⟨t, ht, hρ⟩ := List.mem_flatMap.mp hρ
      exact fit.2.2 _ (Or.inl ⟨t, ht, List.not_mem_nil, List.mem_append_left _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)⟩)
  have radii_pos : ∀ ρ ∈ radii, 0 < ρ := fun ρ hρ => by
    obtain ⟨e, -, hρ⟩ := radii_of ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hρ
        exact fitRadius_pos _ _
      · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hρ
        exact fitRadius_pos _ _
    · obtain ⟨t, -, hρ⟩ := List.mem_flatMap.mp hρ
      exact transitionRadii_pos hρ
  let r' : ℝ := leastOf r_a (radii.map (· / 16))
  have r'0 : 0 < r' := leastOf_pos ra0 fun x hx => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    have := radii_pos ρ hρ
    positivity
  have r'_le : r' ≤ r_a := leastOf_le_self _ _
  have r'_radius : ∀ ρ ∈ radii, 16 * r' ≤ ρ := fun ρ hρ => by
    have := leastOf_le (r := r_a) (List.mem_map.mpr ⟨ρ, hρ, rfl⟩ : ρ / 16 ∈ radii.map (· / 16))
    show 16 * leastOf r_a (radii.map (· / 16)) ≤ ρ
    linarith
  have inside : ∀ z ∈ closure Ωc.larger, z ∈ G.ordinary.complexDomain ∧
      G.ordinary.complexInput z ∈ Metric.ball (germPoint b u) r' := fun z hz => by
    refine ⟨(trial_a z (inA hz)).1, ?_⟩
    show _ ∈ Metric.ball _ (leastOf r_a (radii.map (· / 16)))
    rcases leastOf_mem r_a (radii.map (· / 16)) with h | h
    · rw [h]
      exact (trial_a z (inA hz)).2
    · obtain ⟨ρ, hρ, hρ'⟩ := List.mem_map.mp h
      rw [← hρ']
      obtain ⟨e, he, hρe⟩ := radii_of ρ hρ
      exact (listedFit e he ρ hρe hz).2
  -- the old demand of the new items
  -- the old request
  let O := (A₀.working a.old).controls
  let OI := (A₀.working a.old).items
  have joinsEq : O.retainedJoins = a.working.controls.retainedJoins := a.joins
  have joinsA : ∀ j ∈ O.retainedJoins, j ∈ R.controls.retainedJoins := fun j hj =>
    paysAR.controls.joins (by rw [← joinsEq]; exact hj)
  let askedReq (x : Fin v) : PacketRequest m (n + q) k (Fin.append b u) :=
    { PacketRequest.empty O.ordinary with
      labels := kept.askedLabels items P x
      domainUses := kept.askedUses items P x
      transitions := kept.askedTransitions items P x
      ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
  let room₀ : OrdinaryRoom (n + q) (Fin.append b u) := cutRoom O.ordinary r'0
  let c₀ : PacketRequest m (n + q) k (Fin.append b u) :=
    { O with
      retainedJoins := R.controls.retainedJoins
      minimumSideWeight := max O.minimumSideWeight (level : ℝ)
      minimumSideWeight_positive := lt_max_of_lt_left O.minimumSideWeight_positive
      jetOrder := max O.jetOrder level
      taylorOrder := max O.taylorOrder level
      backstep := max O.backstep (R.controls.backstep + reserve + 1)
      backstep_positive := lt_max_of_lt_left O.backstep_positive
      angularBufferPowers := O.angularBufferPowers ++ powers
      safeIntervalLength := min (min 1 O.safeIntervalLength) (R.controls.safeIntervalLength / 3)
      safeIntervalLength_positive := lt_min (lt_min one_pos O.safeIntervalLength_positive)
        (by have := R.controls.safeIntervalLength_positive; positivity)
      collarWindowConstant := max O.collarWindowConstant R.controls.collarWindowConstant
      collarWindowConstant_positive := lt_max_of_lt_left O.collarWindowConstant_positive
      ordinary := room₀ }
  let R₀ : ListRequest m (n + q) k v (Fin.append b u) := ⟨c₀, fun x => joinDemands (need x) (joinDemands (askedReq x) (OI x))⟩
  -- kept transitions at the selected joins are old
  have keptJoined : ∀ x I, kept.Asked items P x I → ∀ t ∈ I.transitions, t.band ∈ O.retainedJoins → t ∈ (OI x).transitions := by
    intro x I hI
    match hI with
    | .base => exact fun t ht _ => (a.asked x _ .base).transitions t ht
    | .transition (e := e) (t := t₀) he ht₀ =>
      rw [agree e he] at ht₀
      intro t ht hband
      by_cases old₀ : t₀ ∈ (a.working.items e).transitions
      · exact (a.asked x _ (.transition (on he) old₀)).transitions t ht
      · exfalso
        apply old₀
        have hb : t.band = t₀.band := kept.band e x t₀ t ht
        have held : t₀.band ∈ a.working.controls.retainedJoins := by
          rw [← joinsEq, ← hb]
          exact hband
        exact (laterW e he).2.joined t₀ ht₀ held
    | .label he hy =>
      intro t ht _
      rw [kept.label_free] at ht
      exact (List.not_mem_nil ht).elim
    | .use he hy =>
      intro t ht _
      rw [kept.use_free] at ht
      exact (List.not_mem_nil ht).elim
  -- kept items are old or fit a ball of a listed radius
  have covered : ∀ x I, kept.Asked items P x I → I.In (OI x) ∨ ∃ ρ, 16 * r' ≤ ρ ∧ (∀ ρ' ∈ I.radii, ρ ≤ ρ') ∧
      ∀ room : OrdinaryRoom (n + q) (Fin.append b u), closure room.larger ⊆ Metric.ball (germPoint b u) ρ →
        FitsAll (old x).core room (I.request room) := by
    intro x I hI
    match hI with
    | .base => exact Or.inl (a.asked x _ .base)
    | .transition (e := e) (t := t₀) he ht₀ =>
      rw [agree e he] at ht₀
      refine Or.inr ⟨transitionRadius old kept e { t₀ with budget := (⌈t₀.budget⌉₊ : ℝ) },
        r'_radius _ (radii_mem e he _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t₀, ht₀, transitionRadius_mem e t₀⟩))),
        fun ρ' hρ' => ?_, fun room h => ?_⟩
      · rw [kept.transition_ceil e x t₀] at hρ'
        exact fitRadius_le (fun x => (old x).core) (fun x => kept.transition e x { t₀ with budget := (⌈t₀.budget⌉₊ : ℝ) }) x hρ'
      · rw [kept.transition_ceil e x t₀]
        exact fits_of_fitRadius (I := fun x => kept.transition e x { t₀ with budget := (⌈t₀.budget⌉₊ : ℝ) }) h x
    | .label (e := e) (y := y) he hy =>
      rw [agree e he] at hy
      exact Or.inr ⟨labelRadius old kept e y, r'_radius _ (radii_mem e he _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩)))),
        fun ρ' hρ' => fitRadius_le (fun x => (old x).core) (fun x => kept.label e x y) x hρ',
        fun room h => fits_of_fitRadius (I := fun x => kept.label e x y) h x⟩
    | .use (e := e) (y := w) he hw =>
      rw [agree e he] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact Or.inr ⟨useRadius old kept e w, r'_radius _ (radii_mem e he _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨w, hw, rfl⟩)))), fun ρ' hρ' => fitRadius_le (fun x => (old x).core) (fun x => kept.use e x w) x hρ',
          fun room h => fits_of_fitRadius (I := fun x => kept.use e x w) h x⟩
      · obtain ⟨t₀, ht₀, hw⟩ := List.mem_flatMap.mp hw
        exact Or.inr ⟨useRadius old kept e w, r'_radius _ (radii_mem e he _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t₀, ht₀, useRadius_mem hw⟩))), fun ρ' hρ' => fitRadius_le (fun x => (old x).core)
          (fun x => kept.use e x w) x hρ', fun room h => fits_of_fitRadius (I := fun x => kept.use e x w) h x⟩
  -- the old request is later than the old answer
  have laterOld : ∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((A₀.working a.old).member x) (R₀.member x) := by
    intro x _
    refine later_withItems.mpr ⟨⟨⟨⟨fun j hj => joinsA j hj, le_max_left _ _, fun j => le_rfl, le_max_left _ _, le_max_left _ _,
      le_max_left _ _, inter_subset_left, inter_subset_left⟩, fun p hp => List.mem_append_left _ hp,
      (min_le_left _ _).trans (min_le_right _ _), le_max_left _ _⟩, fun j _ => le_rfl⟩, ⟨?_, ?_, ?_⟩⟩
    · exact (demands_join_right (askedReq x) (OI x)).trans (demands_join_right (need x) _)
    · intro r hr fresh
      exfalso
      rcases Finset.mem_union.mp hr with hr | hr
      · rcases Finset.mem_union.mp hr with hr | hr
        · exact fresh hr
        · exact Finset.notMem_empty _ hr
      · rw [(holds x).normalizations] at hr
        exact Finset.notMem_empty _ hr
    · intro t ht hband
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact ht
        · obtain ⟨I, hI, ht'⟩ := KeptItems.mem_askedTransitions ht
          exact keptJoined x I hI t ht' hband
      · obtain ⟨I, hI, ht'⟩ := (holds x).transitions t ht
        exact keptJoined x I hI t ht' hband
  -- the room of the old request fits it
  have closeRoom : closure room₀.larger ⊆ Metric.ball (germPoint b u) (16 * r') := closure_cutRoom O.ordinary r'0
  have fitsOld : ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
      (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x) := by
    intro x _
    have ball (ρ : ℝ) (hρ : 16 * r' ≤ ρ) : closure room₀.larger ⊆ Metric.ball (germPoint b u) ρ :=
      closeRoom.trans (Metric.ball_subset_ball hρ)
    refine fits_of_cover (fun y hy fresh => ?_) (fun y hy fresh => ?_) (fun t ht fresh => ?_) (fun A hA fresh => ?_)
    · have hI : ∃ I, kept.Asked items P x I ∧ y ∈ I.labels := by
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact (fresh hy).elim
          · exact KeptItems.mem_askedLabels hy
        · exact (holds x).labels y hy
      obtain ⟨I, hI, hyI⟩ := hI
      rcases covered x I hI with old' | ⟨ρ, hρ, -, fit⟩
      · exact (fresh (old'.labels hyI)).elim
      · exact ⟨room₀, I.request room₀, fit room₀ (ball ρ hρ), subset_rfl, hyI⟩
    · have hI : ∃ I, kept.Asked items P x I ∧ y ∈ I.uses := by
        rcases List.mem_append.mp hy with hy | hy
        · rcases List.mem_append.mp hy with hy | hy
          · exact (fresh hy).elim
          · exact KeptItems.mem_askedUses hy
        · exact (holds x).uses y hy
      obtain ⟨I, hI, hyI⟩ := hI
      rcases covered x I hI with old' | ⟨ρ, hρ, -, fit⟩
      · exact (fresh (old'.uses y hyI)).elim
      · exact ⟨room₀, I.request room₀, fit room₀ (ball ρ hρ), subset_rfl, hyI⟩
    · have hI : ∃ I, kept.Asked items P x I ∧ t ∈ I.transitions := by
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact (fresh ht).elim
          · exact KeptItems.mem_askedTransitions ht
        · exact (holds x).transitions t ht
      obtain ⟨I, hI, htI⟩ := hI
      rcases covered x I hI with old' | ⟨ρ, hρ, -, fit⟩
      · exact (fresh (old'.transitions t htI)).elim
      · exact ⟨room₀, I.request room₀, fit room₀ (ball ρ hρ), subset_rfl, htI⟩
    · have named : ∀ I, kept.Asked items P x I → ∀ ρ ∈ I.radii, Metric.ball (germPoint b u) ρ ∉
          ((A₀.working a.old).member x).ordinaryDomainRequirements → closure room₀.larger ⊆ Metric.ball (germPoint b u) ρ := by
        intro I hI ρ hρ fresh'
        rcases covered x I hI with old' | ⟨ρ', hρ', le, -⟩
        · exact (fresh' (old'.radii ρ hρ)).elim
        · exact (ball ρ' hρ').trans (Metric.ball_subset_ball (le ρ hρ))
      rcases List.mem_append.mp hA with hA | hA
      · rcases List.mem_append.mp hA with hA | hA
        · exact (fresh hA).elim
        · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hA
          obtain ⟨I, hI, hρI⟩ := KeptItems.mem_askedRadii hρ
          exact named I hI ρ hρI fresh
      · obtain ⟨I, hI, ρ, hρI, rfl⟩ := (holds x).requirements A hA
        exact named I hI ρ hρI fresh
  -- the later old answer
  obtain ⟨a₀', chosen₀, on', pays', joins', kept', boundJ, boundT⟩ := oldLater R₀ rfl (fun x => rfl) le_rfl le_rfl laterOld
  have room' : room₀.larger ⊆ (A₀.working a₀').controls.ordinary.larger := (kept' fitsOld).1
  let O' := (A₀.working a₀').controls
  have paysC : PaysControls c₀ O' := (pays_iff.mp (pays' e₀ (mem_univ e₀)).1).1.of_withItems
  have laterC' : LaterControls O O' := (later_withItems.mp (pays' e₀ (mem_univ e₀)).2).1
  have demands' (x : Fin v) : DemandsIn (R₀.items x) ((A₀.working a₀').items x) :=
    demands_withItems.mp (pays_iff.mp (pays' x (mem_univ x)).1).2
  have contains' : Contains (A₀.working a₀') need univ level powers :=
    ⟨fun x _ => (demands_join_left (need x) _).trans (demands' x), (le_max_right _ _).trans paysC.controls.side,
      (le_max_right _ _).trans paysC.controls.jet, (le_max_right _ _).trans paysC.controls.taylor,
      fun p hp => paysC.buffers p (List.mem_append_right _ hp)⟩
  have safeOld : O'.safeIntervalLength ≤ 1 :=
    (paysC.safe.trans (min_le_left _ _)).trans (min_le_left _ _)
  let jets := readOrder a₀'
  obtain ⟨side, answer⟩ := pay a₀' chosen₀ on' contains' boundJ boundT safeOld
  -- the new controls
  let c : PacketRequest m n k b :=
    { R.controls with
      ordinary := Ωc
      minimumSideWeight := max R.controls.minimumSideWeight side
      minimumSideWeight_positive := lt_max_of_lt_left R.controls.minimumSideWeight_positive
      maximumJoinEpsilon := fun j => if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
        else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)
      maximumJoinEpsilon_positive := fun j => by
        split_ifs
        · exact R.controls.maximumJoinEpsilon_positive j
        · exact lt_min (R.controls.maximumJoinEpsilon_positive j) (by have := O'.maximumJoinEpsilon_positive j; positivity)
      jetOrder := max R.controls.jetOrder jets
      taylorOrder := max R.controls.taylorOrder jets
      collarWindowConstant := O'.collarWindowConstant
      collarWindowConstant_positive := O'.collarWindowConstant_positive }
  have angle : ∀ j, c.maximumJoinEpsilon j ≤ R.controls.maximumJoinEpsilon j := fun j => by
    show (if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
      else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)) ≤ R.controls.maximumJoinEpsilon j
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have follows : FollowsControls G near O' side jets c :=
    { side_le := le_max_right _ _
      ceilings := fun j => by
        show 4 * (if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
          else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)) ≤ O'.maximumJoinEpsilon j
        split_ifs with hj
        · have h1 := paysAR.controls.angle j
          have h2 := a.follows.ceilings j
          have h3 := laterC'.ceilings j (by rw [joinsEq]; exact hj)
          linarith
        · have := min_le_right (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4)
          linarith
      jets_le := le_max_right _ _
      taylor_le := le_max_right _ _
      backstep_lt := by
        show R.controls.backstep < O'.backstep
        have h1 := paysC.controls.backstep
        have h2 : R.controls.backstep + reserve + 1 ≤ c₀.backstep := le_max_right _ _
        linarith [nonnegative]
      close := inA.trans a.follows.close
      room := ⟨r', r'0, (closedBall_cutRoom r'0 ((Metric.closedBall_subset_closedBall (by linarith)).trans
        ball_a)).trans room', inside⟩
      safe := by
        show 3 * O'.safeIntervalLength ≤ R.controls.safeIntervalLength
        have h1 := paysC.safe
        have h2 : c₀.safeIntervalLength ≤ R.controls.safeIntervalLength / 3 := min_le_right _ _
        linarith
      collar := rfl }
  have closedN : ∀ e ∈ P, ClosedItems (Y.atom lists e).core (items e) := fun e he => by
    rw [agree e he]
    exact closeChildren_closed (L e) (R.items e)
  have ordinaryN : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
      t ∈ (Y.atom lists e).core.ordinaryDomain := fun e he t ht => a.ordinary e (on he) t (paysAR.controls.larger (lΩ ht))
  have fitsN : ∀ e ∈ P, OrdinaryRoomFits (Y.atom lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items e) with ordinaryDomainRequirements := [] } := fun e he =>
    (fitΩ e he).demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
  have roomInN : ∀ e ∈ P, RoomInRequirements (c.withItems (items e)) := fun e he A hA hN => by
    have hA' : A ∈ (R.items e).ordinaryDomainRequirements := by
      have h := hA
      rw [agree e he] at h
      exact h
    by_cases old' : A ∈ (a.working.items e).ordinaryDomainRequirements
    · exact inA.trans (a.roomIn e (on he) A old' hN)
    · exact namedΩ e he A hA' old' hN
  have joinsN : O'.retainedJoins = c.retainedJoins := joins'
  have askedN : ∀ x I, kept.Asked items P x I → I.In ((A₀.working a₀').items x) := fun x I hI => by
    obtain ⟨hl, hu, ht⟩ := hI.sub
    have d := demands' x
    refine ⟨fun y hy => d.labels (Finset.mem_union_left _ (Finset.mem_union_right _ (hl hy))), fun y hy => d.uses y ?_,
      fun t ht' => d.transitions t ?_, fun ρ hρ => d.named _ ?_⟩
    · exact List.mem_append_left _ (List.mem_append_right _ (hu y hy))
    · exact List.mem_append_left _ (List.mem_append_right _ (ht t ht'))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ρ, hI.sub_radii ρ hρ, rfl⟩))
  have paidClock : c.backstep + reserve < O'.backstep := by
    have paid := paysC.controls.backstep
    have reserveFits : R.controls.backstep + reserve + 1 ≤ c₀.backstep := le_max_right _ _
    change R.controls.backstep + reserve < O'.backstep
    linarith
  obtain ⟨a', fittedRoom, oldAnswer, working', part', fittedSmall, fittedLarge, fittedKeep⟩ :=
    answer c follows paidClock keep closedN ordinaryN fitsN roomInN on' joinsN askedN
  let c' := c.withRoom fittedRoom
  have keptRoom (fitsR : ∀ e ∈ P, OrdinaryRoomFits (L e)
      ((a.working.member e).withRoom R.controls.ordinary) (R.member e)) : fittedRoom = R.controls.ordinary :=
    (fittedKeep fitsR).trans (keep fitsR)
  have membersN : ∀ e, (planOf a').working.member e = c'.withItems (items e) := fun e => by rw [working']; rfl
  have paysRc : PaysControls R.controls c' :=
    ⟨⟨subset_rfl, le_max_left _ _, angle, le_max_left _ _, le_max_left _ _, le_rfl, fittedSmall.trans sΩ, fittedLarge.trans lΩ⟩, fun _ h => h, le_rfl,
      (le_max_right _ _).trans paysC.collar⟩
  refine ⟨a', part' ▸ subset_rfl, fun e he => ⟨?_, ?_⟩, ?_, fun fitsR => ⟨?_, fun e he => ?_⟩, a₀', ?_, ?_, congrArg (fun Q => Q.controls.backstep) working', ?_, ?_⟩
  · rw [membersN e, agree e he]
    exact pays_iff.mpr ⟨paysRc.withItems, demands_withItems.mpr (demands_closeChildren (L e) (R.items e))⟩
  · rw [membersN e, agree e he]
    obtain ⟨lc, ld⟩ := laterW e he
    refine later_withItems.mpr ⟨⟨lc.toPaysControls.trans paysRc, fun j hj => ?_⟩,
      ⟨ld.toDemandsIn.trans (demands_closeChildren (L e) (R.items e)), ld.new_normalizations, ld.joined⟩⟩
    show a.working.controls.maximumJoinEpsilon j ≤ (if j ∈ a.working.controls.retainedJoins then R.controls.maximumJoinEpsilon j
      else min (R.controls.maximumJoinEpsilon j) (O'.maximumJoinEpsilon j / 4))
    rw [if_pos hj]
    exact lc.ceilings j hj
  · rw [working']
    rfl
  · rw [working']
    show R.controls.ordinary.larger ⊆ fittedRoom.larger
    rw [keptRoom fitsR]
  · rw [membersN e, agree e he]
    have fit := fitΩ e he
    rw [keep fitsR, agree e he] at fit
    exact FitsAll.over (fit.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h) fun A hA fresh => (fitsR e he).2.1 A hA fresh
  · rw [working']
    exact le_rfl
  · rw [working']
    exact le_rfl
  · rw [oldAnswer]
    exact paidClock
  · rw [oldAnswer]
    exact safeOld

/-- A later selected solve asks the original old members, then forms
the kept cuts and rooms of the actual solved root choice. -/
theorem solved_laterAt_rootClock_of_build (central : Bool) {near : Set (ComplexSpace n)} {kept : KeptItems m v}
    {Answer : Type} (planOf : Answer → RootSolvedAnswerPlan A₀ X central near kept)
    (a : RootSolvedAnswerPlan A₀ X central near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ P, items e = closeChildren ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (R.items e))
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items P x (need x))
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (readOrder : ℕ → ℕ)
    (pay : ∀ B : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side (readOrder B) c →
          c.backstep + reserve < (A₀.working a₀).controls.backstep →
          ∀ (closed : ∀ e ∈ P, ClosedItems ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (items e))
            (_ : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
              t ∈ ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core.ordinaryDomain)
            (_ : ∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ P, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items P x I → I.In ((A₀.working a₀).items x)),
          ∃ result : Answer, (planOf result).old = a₀ ∧ (planOf result).working = ⟨c, items⟩ ∧
            (planOf result).part = P)
    (Bnd : A₀.Answer → ℕ)
    (oldLater : ∀ R₀ : ListRequest m (n + q) k v (Fin.append b u), R₀.controls.retainedJoins = R.controls.retainedJoins →
      (∀ x, R₀.items x = joinDemands (need x) (joinDemands
        { PacketRequest.empty (A₀.working a.old).controls.ordinary with
          labels := kept.askedLabels items P x
          domainUses := kept.askedUses items P x
          transitions := kept.askedTransitions items P x
          ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
        ((A₀.working a.old).items x))) →
      R₀.controls.jetOrder ≤ max (A₀.working a.old).controls.jetOrder level →
      R₀.controls.taylorOrder ≤ max (A₀.working a.old).controls.taylorOrder level →
      (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((A₀.working a.old).member x) (R₀.member x)) →
      ∃ a₀' : A₀.Answer, A₀.On a₀' univ ∧
        (∀ x ∈ (univ : Set (Fin v)), PaysFiniteRequest (R₀.member x) ((A₀.working a₀').member x) ∧
          LaterRequestExtension ((A₀.working a.old).member x) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.retainedJoins = R₀.controls.retainedJoins ∧
        ((∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x)) →
          R₀.controls.ordinary.larger ⊆ (A₀.working a₀').controls.ordinary.larger ∧
          ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.jetOrder ≤ Bnd a₀' ∧ (A₀.working a₀').controls.taylorOrder ≤ Bnd a₀') :
    ∃ a' : Answer, P ⊆ (planOf a').part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((planOf a').working.member e) ∧
        LaterRequestExtension (a.working.member e) ((planOf a').working.member e)) ∧
      (planOf a').working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ (planOf a').working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits ((X.withOperandRoot central).atom (solvedLists (X.withOperandRoot central) kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          ((planOf a').working.member e)) ∧
      ∃ a₀ : A₀.Answer, (planOf a').working.controls.jetOrder ≤ max R.controls.jetOrder (readOrder (Bnd a₀)) ∧
        (planOf a').working.controls.taylorOrder ≤ max R.controls.taylorOrder (readOrder (Bnd a₀)) ∧
        (planOf a').working.controls.backstep = R.controls.backstep ∧
        R.controls.backstep + reserve < (A₀.working (planOf a').old).controls.backstep ∧
        (A₀.working (planOf a').old).controls.safeIntervalLength ≤ 1 := by
  refine solved_laterAt_rootClock_in_fitted_room A₀ X central planOf a P R nonempty on later items agree
    need level powers holds reserve nonnegative (fun a₀ => readOrder (Bnd a₀)) Bnd (fun _ => True) ?_ ?_
  · intro a₀ _ on₀ contains orderJ orderT _
    obtain ⟨side, serve⟩ := pay (Bnd a₀) a₀ on₀ contains orderJ orderT
    refine ⟨side, fun c follows clock _ closed ordinary fits roomIn onU joins asked => ?_⟩
    obtain ⟨result, sameOld, working, part⟩ := serve c follows clock closed ordinary fits roomIn onU joins asked
    exact ⟨result, c.ordinary, sameOld, working, part, subset_rfl, subset_rfl, fun _ => rfl⟩
  · intro ask joins items jet taylor later
    obtain ⟨a₀, on₀, paid, joined, keptRoom, jets, taylors⟩ := oldLater ask joins items jet taylor later
    exact ⟨a₀, trivial, on₀, paid, joined, keptRoom, jets, taylors⟩

/-- The later plan with the original signed representative. -/
theorem solved_laterAt_reservedClock_of_build {near : Set (ComplexSpace n)} {kept : KeptItems m v}
    {Answer : Type} (planOf : Answer → SolvedAnswerPlan A₀ X (solvedLists X kept) near kept)
    (a : SolvedAnswerPlan A₀ X (solvedLists X kept) near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ P, items e = closeChildren (X.atom (solvedLists X kept) e).core (R.items e))
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items P x (need x))
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (readOrder : ℕ → ℕ)
    (pay : ∀ B : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side (readOrder B) c →
          c.backstep + reserve < (A₀.working a₀).controls.backstep →
          ∀ (closed : ∀ e ∈ P, ClosedItems (X.atom (solvedLists X kept) e).core (items e))
            (_ : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
              t ∈ (X.atom (solvedLists X kept) e).core.ordinaryDomain)
            (_ : ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ P, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items P x I → I.In ((A₀.working a₀).items x)),
          ∃ result : Answer, (planOf result).old = a₀ ∧ (planOf result).working = ⟨c, items⟩ ∧
            (planOf result).part = P)
    (Bnd : A₀.Answer → ℕ)
    (oldLater : ∀ R₀ : ListRequest m (n + q) k v (Fin.append b u), R₀.controls.retainedJoins = R.controls.retainedJoins →
      (∀ x, R₀.items x = joinDemands (need x) (joinDemands
        { PacketRequest.empty (A₀.working a.old).controls.ordinary with
          labels := kept.askedLabels items P x
          domainUses := kept.askedUses items P x
          transitions := kept.askedTransitions items P x
          ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
        ((A₀.working a.old).items x))) →
      R₀.controls.jetOrder ≤ max (A₀.working a.old).controls.jetOrder level →
      R₀.controls.taylorOrder ≤ max (A₀.working a.old).controls.taylorOrder level →
      (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((A₀.working a.old).member x) (R₀.member x)) →
      ∃ a₀' : A₀.Answer, A₀.On a₀' univ ∧
        (∀ x ∈ (univ : Set (Fin v)), PaysFiniteRequest (R₀.member x) ((A₀.working a₀').member x) ∧
          LaterRequestExtension ((A₀.working a.old).member x) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.retainedJoins = R₀.controls.retainedJoins ∧
        ((∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x)) →
          R₀.controls.ordinary.larger ⊆ (A₀.working a₀').controls.ordinary.larger ∧
          ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.jetOrder ≤ Bnd a₀' ∧ (A₀.working a₀').controls.taylorOrder ≤ Bnd a₀') :
    ∃ a' : Answer, P ⊆ (planOf a').part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((planOf a').working.member e) ∧
        LaterRequestExtension (a.working.member e) ((planOf a').working.member e)) ∧
      (planOf a').working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ (planOf a').working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          ((planOf a').working.member e)) ∧
      ∃ a₀ : A₀.Answer, (planOf a').working.controls.jetOrder ≤ max R.controls.jetOrder (readOrder (Bnd a₀)) ∧
        (planOf a').working.controls.taylorOrder ≤ max R.controls.taylorOrder (readOrder (Bnd a₀)) ∧
        (planOf a').working.controls.backstep = R.controls.backstep ∧
        R.controls.backstep + reserve < (A₀.working (planOf a').old).controls.backstep ∧
        (A₀.working (planOf a').old).controls.safeIntervalLength ≤ 1 := by
  let chosen (p : SolvedAnswerPlan A₀ X (solvedLists X kept) near kept) : RootSolvedAnswerPlan A₀ X false near kept :=
    { old := p.old, on := p.on, working := p.working, part := p.part, closed := p.closed, ordinary := p.ordinary,
      fits := p.fits, roomIn := p.roomIn, side := p.side, jets := p.jets, follows := p.follows,
      joins := p.joins, asked := p.asked }
  exact solved_laterAt_rootClock_of_build A₀ X false (fun a' => chosen (planOf a')) (chosen a) P R nonempty on later
    items agree need level powers holds reserve nonnegative readOrder pay Bnd oldLater

/-- Use the same later plan when its builder has no earlier clock guard. -/
theorem solved_laterAt_of_build {near : Set (ComplexSpace n)} {kept : KeptItems m v}
    {Answer : Type} (planOf : Answer → SolvedAnswerPlan A₀ X (solvedLists X kept) near kept)
    (a : SolvedAnswerPlan A₀ X (solvedLists X kept) near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ P, items e = closeChildren (X.atom (solvedLists X kept) e).core (R.items e))
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items P x (need x))
    (pay : ∀ B : ℕ, ∃ jets : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c →
          ∀ (closed : ∀ e ∈ P, ClosedItems (X.atom (solvedLists X kept) e).core (items e))
            (_ : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
              t ∈ (X.atom (solvedLists X kept) e).core.ordinaryDomain)
            (_ : ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ P, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items P x I → I.In ((A₀.working a₀).items x)),
          ∃ result : Answer, (planOf result).old = a₀ ∧ (planOf result).working = ⟨c, items⟩ ∧
            (planOf result).part = P)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (Bnd : A₀.Answer → ℕ)
    (oldLater : ∀ R₀ : ListRequest m (n + q) k v (Fin.append b u), R₀.controls.retainedJoins = R.controls.retainedJoins →
      (∀ x, R₀.items x = joinDemands (need x) (joinDemands
        { PacketRequest.empty (A₀.working a.old).controls.ordinary with
          labels := kept.askedLabels items P x
          domainUses := kept.askedUses items P x
          transitions := kept.askedTransitions items P x
          ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
        ((A₀.working a.old).items x))) →
      R₀.controls.jetOrder ≤ max (A₀.working a.old).controls.jetOrder level →
      R₀.controls.taylorOrder ≤ max (A₀.working a.old).controls.taylorOrder level →
      (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((A₀.working a.old).member x) (R₀.member x)) →
      ∃ a₀' : A₀.Answer, A₀.On a₀' univ ∧
        (∀ x ∈ (univ : Set (Fin v)), PaysFiniteRequest (R₀.member x) ((A₀.working a₀').member x) ∧
          LaterRequestExtension ((A₀.working a.old).member x) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.retainedJoins = R₀.controls.retainedJoins ∧
        ((∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x)) →
          R₀.controls.ordinary.larger ⊆ (A₀.working a₀').controls.ordinary.larger ∧
          ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.jetOrder ≤ Bnd a₀' ∧ (A₀.working a₀').controls.taylorOrder ≤ Bnd a₀') :
    ∃ a' : Answer, P ⊆ (planOf a').part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((planOf a').working.member e) ∧
        LaterRequestExtension (a.working.member e) ((planOf a').working.member e)) ∧
      (planOf a').working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ (planOf a').working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          ((planOf a').working.member e)) ∧
      ∃ a₀ : A₀.Answer, (planOf a').working.controls.jetOrder ≤ max R.controls.jetOrder (pay (Bnd a₀)).choose ∧
        (planOf a').working.controls.taylorOrder ≤ max R.controls.taylorOrder (pay (Bnd a₀)).choose ∧
        (planOf a').working.controls.backstep = R.controls.backstep ∧
        R.controls.backstep + reserve < (A₀.working (planOf a').old).controls.backstep ∧
        (A₀.working (planOf a').old).controls.safeIntervalLength ≤ 1 := by
  refine solved_laterAt_reservedClock_of_build A₀ X planOf a P R nonempty on later items agree
    need level powers holds reserve nonnegative (fun B => (pay B).choose) ?_ Bnd oldLater
  intro B a₀ on contains orderJ orderT
  obtain ⟨side, answer⟩ := (pay B).choose_spec a₀ on contains orderJ orderT
  exact ⟨side, fun c follows _ => answer c follows⟩

/-- The later request of an ordinary solved answer, using its plan. -/
theorem solved_laterAt {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept)
    (a : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ P, items e = closeChildren (X.atom (solvedLists X kept) e).core (R.items e))
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items P x (need x))
    (pay : ∀ B : ℕ, ∃ jets : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c →
          ∀ (closed : ∀ e ∈ P, ClosedItems (X.atom (solvedLists X kept) e).core (items e))
            (_ : ∀ e ∈ P, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
              t ∈ (X.atom (solvedLists X kept) e).core.ordinaryDomain)
            (_ : ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ P, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items P x I → I.In ((A₀.working a₀).items x)),
          ∃ a : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept, a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧
            a.part = P)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (Bnd : A₀.Answer → ℕ)
    (oldLater : ∀ R₀ : ListRequest m (n + q) k v (Fin.append b u), R₀.controls.retainedJoins = R.controls.retainedJoins →
      (∀ x, R₀.items x = joinDemands (need x) (joinDemands
        { PacketRequest.empty (A₀.working a.old).controls.ordinary with
          labels := kept.askedLabels items P x
          domainUses := kept.askedUses items P x
          transitions := kept.askedTransitions items P x
          ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
        ((A₀.working a.old).items x))) →
      R₀.controls.jetOrder ≤ max (A₀.working a.old).controls.jetOrder level →
      R₀.controls.taylorOrder ≤ max (A₀.working a.old).controls.taylorOrder level →
      (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((A₀.working a.old).member x) (R₀.member x)) →
      ∃ a₀' : A₀.Answer, A₀.On a₀' univ ∧
        (∀ x ∈ (univ : Set (Fin v)), PaysFiniteRequest (R₀.member x) ((A₀.working a₀').member x) ∧
          LaterRequestExtension ((A₀.working a.old).member x) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.retainedJoins = R₀.controls.retainedJoins ∧
        ((∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) (R₀.member x)) →
          R₀.controls.ordinary.larger ⊆ (A₀.working a₀').controls.ordinary.larger ∧
          ∀ x ∈ (univ : Set (Fin v)), OrdinaryRoomFits (old x).core
            (((A₀.working a.old).member x).withRoom R₀.controls.ordinary) ((A₀.working a₀').member x)) ∧
        (A₀.working a₀').controls.jetOrder ≤ Bnd a₀' ∧ (A₀.working a₀').controls.taylorOrder ≤ Bnd a₀') :
    ∃ a' : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept, P ⊆ a'.part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) (a'.working.member e) ∧
        LaterRequestExtension (a.working.member e) (a'.working.member e)) ∧
      a'.working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ a'.working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (a'.working.member e)) ∧
      ∃ a₀ : A₀.Answer, a'.working.controls.jetOrder ≤ max R.controls.jetOrder (pay (Bnd a₀)).choose ∧
        a'.working.controls.taylorOrder ≤ max R.controls.taylorOrder (pay (Bnd a₀)).choose ∧
        a'.working.controls.backstep = R.controls.backstep ∧
        R.controls.backstep + reserve < (A₀.working a'.old).controls.backstep ∧
        (A₀.working a'.old).controls.safeIntervalLength ≤ 1 :=
  solved_laterAt_of_build A₀ X (Answer := SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept)
    (fun result => result.plan) a.plan P R nonempty on later items agree
    need level powers holds pay reserve nonnegative Bnd oldLater

/-- An answer at some members has a later answer at every later request of these members, which keeps the selected joins and, where the
room of the later request fits, this room. Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:34–77,280–313`. -/
theorem solved_later_reserved {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept)
    (a : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e)) :
    ∃ a' : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept, P ⊆ a'.part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) (a'.working.member e) ∧
        LaterRequestExtension (a.working.member e) (a'.working.member e)) ∧
      a'.working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ a'.working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (a'.working.member e)) ∧ a'.working.controls.backstep = R.controls.backstep ∧
      R.controls.backstep + reserve < (A₀.working a'.old).controls.backstep ∧
      (A₀.working a'.old).controls.safeIntervalLength ≤ 1 := by
  obtain ⟨need, level, powers, holds, pay⟩ := exists_solvedAnswer A₀ X V' branch estimates (solvedLists X kept) (solvedLists_background_fits X kept)
    (fun e => closeChildren (X.atom (solvedLists X kept) e).core (R.items e)) P
  obtain ⟨a', part, pays, joins, room, _, _, _, backstep, early, length⟩ := solved_laterAt A₀ X V' branch estimates a P R nonempty on later _
    (fun _ _ => rfl) need level powers holds pay reserve nonnegative
    (fun a₀ => max (A₀.working a₀).controls.jetOrder (A₀.working a₀).controls.taylorOrder)
    (fun R₀ _ _ _ _ laterOld => by
      obtain ⟨a₀', on', pays', joins', kept'⟩ := A₀.later a.old univ R₀ ⟨nonempty.some, mem_univ _⟩ a.on laterOld
      exact ⟨a₀', on', pays', joins', kept', le_max_left _ _, le_max_right _ _⟩)
  exact ⟨a', part, pays, joins, room, backstep, early, length⟩

/-- Later answers satisfy the list's extension clause. -/
theorem solved_later {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept)
    (a : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e)) :
    ∃ a' : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept, P ⊆ a'.part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) (a'.working.member e) ∧
        LaterRequestExtension (a.working.member e) (a'.working.member e)) ∧
      a'.working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ a'.working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (a'.working.member e)) := by
  obtain ⟨next, onNext, paid, joins, room, _, _, _⟩ :=
    solved_later_reserved A₀ X V' branch estimates a P R 0 le_rfl nonempty on later
  exact ⟨next, onNext, paid, joins, room⟩

#print axioms solved_laterAt_rootClock_of_build
#print axioms solved_laterAt_rootClock_for_oldControls
#print axioms solved_laterAt_rootClock_in_fitted_room
#print axioms solved_laterAt_reservedClock_of_build
#print axioms solved_later_reserved

/-- An answer without selected joins at some members has its later answers at the later requests with given items and
joins and orders at most a bound, with orders at most one bound: the old demand of the items comes first, and the later
old answers have one bound of their orders. Source: `03-separation.tex:91–112,132–147,1107–1115`;
`04-calculus.tex:34–77,280–313,494–537`. -/
theorem solved_laterBounded {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept)
    (a : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept) (P : Set (Fin v)) (nonempty : P.Nonempty)
    (on : P ⊆ a.part) (empty : a.working.controls.retainedJoins = ∅) (R₀ : ListRequest m n k v b) (T : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e)) →
      ∃ a' : SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept, P ⊆ a'.part ∧
        (∀ e ∈ P, PaysFiniteRequest (R.member e) (a'.working.member e) ∧
          LaterRequestExtension (a.working.member e) (a'.working.member e)) ∧
        a'.working.controls.retainedJoins = R.controls.retainedJoins ∧
        ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
            (R.member e)) →
          R.controls.ordinary.larger ⊆ a'.working.controls.ordinary.larger ∧
          ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core
            ((a.working.member e).withRoom R.controls.ordinary) (a'.working.member e)) ∧
        a'.working.controls.jetOrder ≤ bound ∧ a'.working.controls.taylorOrder ≤ bound := by
  classical
  let items : Fin v → PacketRequest m n k b := fun e => closeChildren (X.atom (solvedLists X kept) e).core (R₀.items e)
  obtain ⟨need, level, powers, holds, pay⟩ := exists_solvedAnswer A₀ X V' branch estimates (solvedLists X kept) (solvedLists_background_fits X kept) items P
  let O := (A₀.working a.old).controls
  let template : ListRequest m (n + q) k v (Fin.append b u) :=
    ⟨{ O with retainedJoins := R₀.controls.retainedJoins }, fun x => joinDemands (need x) (joinDemands
      { PacketRequest.empty O.ordinary with
        labels := kept.askedLabels items P x
        domainUses := kept.askedUses items P x
        transitions := kept.askedTransitions items P x
        ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
      ((A₀.working a.old).items x))⟩
  have emptyO : O.retainedJoins = ∅ := a.joins.trans empty
  obtain ⟨B, bounded⟩ := A₀.later_bounded a.old univ ⟨nonempty.some, mem_univ _⟩ a.on emptyO template
    (max (max O.jetOrder level) (max O.taylorOrder level))
  refine ⟨max T (pay B).choose, fun R joins same orderJ orderT later => ?_⟩
  obtain ⟨a', part, pays, joinsA, room, a₀, boundJ, boundT, _, _, _⟩ := solved_laterAt A₀ X V' branch estimates a P R nonempty on
    later items (fun e he => by simp only [items, same e he]) need level powers holds pay 0 le_rfl (fun _ => B)
    (fun R₁ joins₁ items₁ jet₁ taylor₁ later₁ => by
      obtain ⟨a₀', on', pays', joins', kept', jet', taylor'⟩ := bounded R₁ (joins₁.trans joins) (fun x _ => items₁ x)
        (jet₁.trans (le_max_left _ _)) (taylor₁.trans (le_max_right _ _)) later₁
      exact ⟨a₀', on', pays', joins', kept', jet', taylor'⟩)
  exact ⟨a', part, pays, joinsA, room, boundJ.trans (max_le_max orderJ le_rfl), boundT.trans (max_le_max orderT le_rfl)⟩

#print axioms solved_laterAt_of_build
#print axioms solved_laterAt

/-- The answered requests of the solved list, from the estimates and the columns. Source: `03-separation.tex:91–112,1107–1115`. -/
theorem exists_solvedAnswersOn [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (columns : SolvedColumns A₀ V' branch) :
    Nonempty (ListAnswers V' (X.atom (solvedLists X kept)) g') := by
  refine ⟨
    { Answer := SolvedAnswer A₀ X V' branch g' (solvedLists X kept) near kept
      working := fun a => a.working
      On := fun a P => P ⊆ a.part
      on_subset := fun a P P' sub on => sub.trans on
      cuts := fun a e on => (a.closed e (on (mem_singleton e))).cuts a.working.controls
      cuts_canonical := fun _ _ _ _ _ => rfl
      ordinary := fun a e on => a.ordinary e (on (mem_singleton e))
      fits := fun a e on => ⟨a.fits e (on (mem_singleton e)),
        backgroundRoomFits_of_fits (a.fits e (on (mem_singleton e))) rfl rfl (solvedLists_background_transition X kept e)
          (solvedLists_background_use X kept e) (fun _ old => (List.not_mem_nil old).elim),
        a.roomIn e (on (mem_singleton e))⟩
      initial := fun R => ?_
      later := fun a P R nonempty on later => solved_later A₀ X V' branch estimates a P R nonempty on later
      later_bounded := fun a P nonempty on empty R₀ T => solved_laterBounded A₀ X V' branch estimates a P nonempty on empty R₀ T
      good := fun a => ⟨(A₀.good a.old).index, (A₀.good a.old).finite, (columns a.old).choose⟩
      reply := fun a {_} index on ι A rooms carries seed lifts δ hδ =>
        (a.reply index on ι A rooms carries seed lifts δ hδ).anti fun l o => by
          obtain ⟨value, owner, offset, period⟩ := (columns a.old).choose_spec
          exact (solvedSweeps_sets A₀ V' branch value owner offset period δ l o).subset }⟩
  · obtain ⟨ceiling, positive, answer⟩ :=
      solved_initial A₀ X V' branch opened contains estimates (solvedLists X kept) (solvedLists_background_fits X kept) R
    refine ⟨ceiling, positive, fun Rw sameW => ?_⟩
    obtain ⟨room, opened', inside, bound, W₀, serve⟩ := answer Rw sameW
    exact ⟨room, opened', inside, bound, W₀, fun R' before below => by
      obtain ⟨a, W, on, members, later, joins, larger, orderJ, orderT, same⟩ := serve R' before below
      exact ⟨a, W, on, members, later, joins, larger, orderJ, orderT, same⟩⟩

/-- The selected solved answers and their item lists. -/
theorem exists_solvedAnswers [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (columns : SolvedColumns A₀ V' branch) :
    ∃ lists : Fin v → ItemDomainLists m n b, Nonempty (ListAnswers V' (X.atom lists) g') :=
  ⟨solvedLists X kept, exists_solvedAnswersOn A₀ X V' branch opened contains estimates columns⟩

#print axioms exists_solvedAnswersOn
#print axioms solved_later
#print axioms solved_laterBounded
#print axioms exists_solvedAnswers

end Main

end Hilbert16.CleanRoom.Series
