import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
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
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.RequestRooms.AngularRooms
/-! # The answers of a solved list

An old list which contains the equations of a regular square has answered requests. The solved scalars, with their
re-expanded coefficients, are answered over a served chart of the graph. An answer of the solved list is an old answer for
its members and for all equations, with a new finite request which the old one pays. The growth constants and the old
transitions which pay a new transition are chosen first; the latter do not depend on the derivatives which are asked. So a
later request at a selected join asks no new old transition there.
Source: `03-separation.tex:91–205,1107–1115`; `04-calculus.tex:34–77,95–158,210–241,280–313,407–429,943–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-! ### The members -/

/-- The solved members of an old list on one real room of the graph, over one frame.
Source: `04-calculus.tex:210–241,905–1004,1018–1105`. -/
structure SolvedMembers (G : LiftedImplicitGraph S R B) {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
    (old : Fin v → FrameAtom Ko) (C' : PacketCore G.Lift F n b) where
  room : PullRoom G
  Mark : Type
  path : G.Lift → Mark
  clean : Fin v → Bool
  positive : ∀ e, clean e = true → (old e).core.tree.array.IsPositive
  inside : ∀ e, ∀ y ∈ room.realDomain, realOrdinaryGraphInput y (room.value y) ∈ (old e).core.realDomain
  marks : ∀ e, ∀ y ∈ room.realDomain,
    (old e).core.realLift (realOrdinaryGraphInput y (room.value y)) = G.erase (room.realLift y)
  tag : G.Lift
  direction : Fin (n + k)
  backgroundAtlas : ∀ e, (seriesCore G room path (old e).core (clean e) (positive e) (inside e) (marks e)).backgroundAtlas =
    C'.backgroundAtlas
  background : ∀ e, (seriesCore G room path (old e).core (clean e) (positive e) (inside e) (marks e)).background = C'.background
  logarithm : ∀ e, (seriesCore G room path (old e).core (clean e) (positive e) (inside e) (marks e)).logarithm = C'.logarithm
  realLift : room.realLift = C'.realLift
  freeDomain : room.freeDomain = C'.freeDomain

namespace SolvedMembers

variable {G : LiftedImplicitGraph S R B} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {C' : PacketCore G.Lift F n b}

/-- The solved core of a member. -/
def core (X : SolvedMembers G old C') (e : Fin v) : PacketCore G.Lift F n b :=
  seriesCore G X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)

/-- The solved members over their frame, with given ordinary domains of their items. -/
def atom (X : SolvedMembers G old C') (lists : Fin v → ItemDomainLists m n b) (e : Fin v) : FrameAtom C' where
  core := listedCore (X.core e) X.tag X.direction (lists e)
  backgroundAtlas_frame := X.backgroundAtlas e
  background_frame := X.background e
  logarithm_frame := X.logarithm e
  realLift_frame := X.realLift
  freeDomain_frame := X.freeDomain

end SolvedMembers

/-! ### Closed demands -/

/-- The demands contain the uses of the children in the canonical truncations of all transitions.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/
structure ClosedItems {T : Type} (K : PacketCore T F n b) (Q : PacketRequest m n k b) : Prop where
  main : ∀ t ∈ Q.transitions, ∀ a ∈ (sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).terms,
    ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
       owner := t.band, region := .fringe } : PacketDomainUse m) ∈ Q.domainUses
  background : ∀ l sign j, ∀ t ∈ Q.transitions, t.Matches sign j 0 →
    ∀ a ∈ (sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).terms,
      ({ sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l, owner := j,
         region := .fringe } : PacketDomainUse m) ∈ Q.domainUses

/-- The canonical truncations of closed demands. -/
def ClosedItems.cuts {T : Type} {K : PacketCore T F n b} {Q : PacketRequest m n k b} (h : ClosedItems K Q)
    (c : PacketRequest m n k b) : WorkingCuts K (c.withItems Q) where
  truncation t _ := sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget
  truncation_terms t _ a ha :=
    (((sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha).2
  child_use := h.main
  backgroundTruncation l sign j t _ _ := sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget
  backgroundTruncation_terms l sign j t _ _ a ha :=
    (((sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mp ha).2
  background_child_use := h.background

/-! ### Kept old items -/

/-- Finitely many labels, uses and transitions, and finitely many radii of balls about the ordinary point in which the room of an
answer lies (named neighbourhoods of the point). -/
structure ItemSet (m : ℕ) where
  labels : Finset (Bool × PacketLabel m)
  uses : List (PacketDomainUse m)
  transitions : List (TransitionRequest m)
  radii : List ℝ := []
  radii_pos : ∀ ρ ∈ radii, 0 < ρ := by intro _ h; exact absurd h List.not_mem_nil

/-- The old items which pay an item of a solved member. They are chosen before every request, so that they do not depend on the
derivatives which are asked. A new transition is paid by old transitions of its own band, and labels and uses are paid
without transitions. Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:494–537,1009–1093`. -/
structure KeptItems (m v : ℕ) where
  base : Fin v → ItemSet m
  transition : Fin v → Fin v → TransitionRequest m → ItemSet m
  label : Fin v → Fin v → Bool × PacketLabel m → ItemSet m
  use : Fin v → Fin v → PacketDomainUse m → ItemSet m
  band : ∀ e x t, ∀ t' ∈ (transition e x t).transitions, t'.band = t.band
  label_free : ∀ e x y, (label e x y).transitions = []
  use_free : ∀ e x y, (use e x y).transitions = []
  /-- The old items which pay a transition depend on its budget through its integer ceiling only. -/
  transition_ceil : ∀ e x t, transition e x t = transition e x { t with budget := (⌈t.budget⌉₊ : ℝ) }

/-- The items of an item set are among the demands of a request. -/
structure ItemSet.In {n k : ℕ} {b : Space n} (I : ItemSet m) (Q : PacketRequest m n k b) : Prop where
  labels : I.labels ⊆ Q.labels
  uses : ∀ y ∈ I.uses, y ∈ Q.domainUses
  transitions : ∀ t ∈ I.transitions, t ∈ Q.transitions
  radii : ∀ ρ ∈ I.radii, Metric.ball (fun j => (b j : ℂ)) ρ ∈ Q.ordinaryDomainRequirements

/-- The kept items of the demands of some members at one old member. -/
inductive KeptItems.Asked (K : KeptItems m v) (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) (x : Fin v) :
    ItemSet m → Prop
  | base : K.Asked items part x (K.base x)
  | transition {e : Fin v} (he : e ∈ part) {t : TransitionRequest m} (ht : t ∈ (items e).transitions) :
      K.Asked items part x (K.transition e x t)
  | label {e : Fin v} (he : e ∈ part) {y : Bool × PacketLabel m} (hy : y ∈ (items e).labels) :
      K.Asked items part x (K.label e x y)
  | use {e : Fin v} (he : e ∈ part) {y : PacketDomainUse m} (hy : y ∈ (items e).domainUses) :
      K.Asked items part x (K.use e x y)

/-- An old demand asks kept items only, at any derivatives. -/
structure KeptItems.Holds (K : KeptItems m v) (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) (x : Fin v)
    {n₀ : ℕ} {b₀ : Space n₀} (Q : PacketRequest m n₀ k b₀) : Prop where
  labels : ∀ y ∈ Q.labels, ∃ I, K.Asked items part x I ∧ y ∈ I.labels
  uses : ∀ y ∈ Q.domainUses, ∃ I, K.Asked items part x I ∧ y ∈ I.uses
  transitions : ∀ t ∈ Q.transitions, ∃ I, K.Asked items part x I ∧ t ∈ I.transitions
  normalizations : Q.normalizations = ∅
  requirements : ∀ U ∈ Q.ordinaryDomainRequirements, ∃ I, K.Asked items part x I ∧
    ∃ ρ ∈ I.radii, U = Metric.ball (fun j => (b₀ j : ℂ)) ρ

namespace KeptItems

variable (K : KeptItems m v) (items : Fin v → PacketRequest m n k b)

open Classical in
/-- The labels of all kept items which the items of some members ask of one old member. -/
def askedLabels (part : Set (Fin v)) (x : Fin v) : Finset (Bool × PacketLabel m) :=
  (K.base x).labels ∪ (Finset.univ.filter (· ∈ part)).biUnion fun e =>
    (((items e).transitions.toFinset.biUnion fun t => (K.transition e x t).labels) ∪
      ((items e).labels.biUnion fun y => (K.label e x y).labels)) ∪
      ((items e).domainUses.toFinset.biUnion fun y => (K.use e x y).labels)

open Classical in
/-- The uses of all kept items which the items of some members ask of one old member. -/
def askedUses (part : Set (Fin v)) (x : Fin v) : List (PacketDomainUse m) :=
  (K.base x).uses ++ ((List.finRange v).filter fun e => decide (e ∈ part)).flatMap fun e =>
    (((items e).transitions.flatMap fun t => (K.transition e x t).uses) ++
      ((items e).labels.toList.flatMap fun y => (K.label e x y).uses)) ++
      ((items e).domainUses.flatMap fun y => (K.use e x y).uses)

open Classical in
/-- The transitions of all kept items which the items of some members ask of one old member. -/
def askedTransitions (part : Set (Fin v)) (x : Fin v) : List (TransitionRequest m) :=
  (K.base x).transitions ++ ((List.finRange v).filter fun e => decide (e ∈ part)).flatMap fun e =>
    (((items e).transitions.flatMap fun t => (K.transition e x t).transitions) ++
      ((items e).labels.toList.flatMap fun y => (K.label e x y).transitions)) ++
      ((items e).domainUses.flatMap fun y => (K.use e x y).transitions)

open Classical in
/-- The radii of all kept items which the items of some members ask of one old member. -/
def askedRadii (part : Set (Fin v)) (x : Fin v) : List ℝ :=
  (K.base x).radii ++ ((List.finRange v).filter fun e => decide (e ∈ part)).flatMap fun e =>
    (((items e).transitions.flatMap fun t => (K.transition e x t).radii) ++
      ((items e).labels.toList.flatMap fun y => (K.label e x y).radii)) ++
      ((items e).domainUses.flatMap fun y => (K.use e x y).radii)

variable {K items}

/-- An asked kept item lies among all asked items. -/
theorem Asked.sub {part : Set (Fin v)} {x : Fin v} {I : ItemSet m} (h : K.Asked items part x I) :
    I.labels ⊆ K.askedLabels items part x ∧ (∀ y ∈ I.uses, y ∈ K.askedUses items part x) ∧
      ∀ t ∈ I.transitions, t ∈ K.askedTransitions items part x := by
  classical
  cases h with
  | base => exact ⟨Finset.subset_union_left, fun y hy => List.mem_append_left _ hy, fun t ht => List.mem_append_left _ ht⟩
  | transition he ht =>
    have hf : _ ∈ Finset.univ.filter (· ∈ part) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hl : _ ∈ (List.finRange v).filter fun e => decide (e ∈ part) := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true he⟩
    refine ⟨fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hf, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr ht, hy⟩))⟩), fun y hy => ?_, fun t' ht' => ?_⟩
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, hy⟩))⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, ht'⟩))⟩)
  | label he hy =>
    have hf : _ ∈ Finset.univ.filter (· ∈ part) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hl : _ ∈ (List.finRange v).filter fun e => decide (e ∈ part) := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true he⟩
    refine ⟨fun y' hy' => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hf, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hy, hy'⟩))⟩), fun y' hy' => ?_, fun t' ht' => ?_⟩
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr hy, hy'⟩))⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr hy, ht'⟩))⟩)
  | use he hy =>
    have hf : _ ∈ Finset.univ.filter (· ∈ part) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hl : _ ∈ (List.finRange v).filter fun e => decide (e ∈ part) := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true he⟩
    refine ⟨fun y' hy' => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hf, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hy, hy'⟩)⟩), fun y' hy' => ?_, fun t' ht' => ?_⟩
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hy, hy'⟩)⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hy, ht'⟩)⟩)

/-- Every asked label comes from an asked kept item. -/
theorem mem_askedLabels {part : Set (Fin v)} {x : Fin v} {y : Bool × PacketLabel m} (h : y ∈ K.askedLabels items part x) :
    ∃ I, K.Asked items part x I ∧ y ∈ I.labels := by
  classical
  rcases Finset.mem_union.mp h with h | h
  · exact ⟨_, .base, h⟩
  · obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp h
    have he' : e ∈ part := (Finset.mem_filter.mp he).2
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp h
        exact ⟨_, .transition he' (List.mem_toFinset.mp ht), h⟩
      · obtain ⟨y', hy', h⟩ := Finset.mem_biUnion.mp h
        exact ⟨_, .label he' hy', h⟩
    · obtain ⟨w, hw, h⟩ := Finset.mem_biUnion.mp h
      exact ⟨_, .use he' (List.mem_toFinset.mp hw), h⟩

/-- Every asked use comes from an asked kept item. -/
theorem mem_askedUses {part : Set (Fin v)} {x : Fin v} {y : PacketDomainUse m} (h : y ∈ K.askedUses items part x) :
    ∃ I, K.Asked items part x I ∧ y ∈ I.uses := by
  classical
  rcases List.mem_append.mp h with h | h
  · exact ⟨_, .base, h⟩
  · obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
    have he' : e ∈ part := of_decide_eq_true (List.mem_filter.mp he).2
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
        exact ⟨_, .transition he' ht, h⟩
      · obtain ⟨y', hy', h⟩ := List.mem_flatMap.mp h
        exact ⟨_, .label he' (Finset.mem_toList.mp hy'), h⟩
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      exact ⟨_, .use he' hw, h⟩

/-- Every asked transition comes from an asked kept item. -/
theorem mem_askedTransitions {part : Set (Fin v)} {x : Fin v} {t : TransitionRequest m}
    (h : t ∈ K.askedTransitions items part x) : ∃ I, K.Asked items part x I ∧ t ∈ I.transitions := by
  classical
  rcases List.mem_append.mp h with h | h
  · exact ⟨_, .base, h⟩
  · obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
    have he' : e ∈ part := of_decide_eq_true (List.mem_filter.mp he).2
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨t', ht', h⟩ := List.mem_flatMap.mp h
        exact ⟨_, .transition he' ht', h⟩
      · obtain ⟨y', hy', h⟩ := List.mem_flatMap.mp h
        exact ⟨_, .label he' (Finset.mem_toList.mp hy'), h⟩
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      exact ⟨_, .use he' hw, h⟩

/-- The asked items depend only on the items, not on the numerical controls or the derivative words. -/
theorem asked_same {items' : Fin v → PacketRequest m n k b} (same : ∀ e, (items e).SameItems (items' e)) (part : Set (Fin v))
    (x : Fin v) : K.askedLabels items' part x = K.askedLabels items part x ∧ K.askedUses items' part x = K.askedUses items part x ∧
      K.askedTransitions items' part x = K.askedTransitions items part x := by
  have hl : ∀ e, (items' e).labels = (items e).labels := fun e => (same e).labels
  have hu : ∀ e, (items' e).domainUses = (items e).domainUses := fun e => (same e).domainUses
  have ht : ∀ e, (items' e).transitions = (items e).transitions := fun e => (same e).transitions
  simp only [askedLabels, askedUses, askedTransitions, hl, hu, ht]
  exact ⟨trivial, trivial, trivial⟩

/-- The radii of an asked kept item lie among all asked radii. -/
theorem Asked.sub_radii {part : Set (Fin v)} {x : Fin v} {I : ItemSet m} (h : K.Asked items part x I) :
    ∀ ρ ∈ I.radii, ρ ∈ K.askedRadii items part x := by
  classical
  intro ρ hρ
  cases h with
  | base => exact List.mem_append_left _ hρ
  | transition he ht =>
    have hl : _ ∈ (List.finRange v).filter fun e => decide (e ∈ part) := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true he⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, hρ⟩))⟩)
  | label he hy =>
    have hl : _ ∈ (List.finRange v).filter fun e => decide (e ∈ part) := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true he⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr hy, hρ⟩))⟩)
  | use he hy =>
    have hl : _ ∈ (List.finRange v).filter fun e => decide (e ∈ part) := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true he⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hl, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, hy, hρ⟩)⟩)

/-- Every asked radius comes from an asked kept item. -/
theorem mem_askedRadii {part : Set (Fin v)} {x : Fin v} {ρ : ℝ} (h : ρ ∈ K.askedRadii items part x) :
    ∃ I, K.Asked items part x I ∧ ρ ∈ I.radii := by
  classical
  rcases List.mem_append.mp h with h | h
  · exact ⟨_, .base, h⟩
  · obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
    have he' : e ∈ part := of_decide_eq_true (List.mem_filter.mp he).2
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨t', ht', h⟩ := List.mem_flatMap.mp h
        exact ⟨_, .transition he' ht', h⟩
      · obtain ⟨y', hy', h⟩ := List.mem_flatMap.mp h
        exact ⟨_, .label he' (Finset.mem_toList.mp hy'), h⟩
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      exact ⟨_, .use he' hw, h⟩

/-- The asked radii are positive. -/
theorem askedRadii_pos {part : Set (Fin v)} {x : Fin v} {ρ : ℝ} (h : ρ ∈ K.askedRadii items part x) : 0 < ρ := by
  obtain ⟨I, -, h⟩ := mem_askedRadii h
  exact I.radii_pos ρ h

/-- The asked radii depend only on the items. -/
theorem askedRadii_same {items' : Fin v → PacketRequest m n k b} (same : ∀ e, (items e).SameItems (items' e)) (part : Set (Fin v))
    (x : Fin v) : K.askedRadii items' part x = K.askedRadii items part x := by
  have hl : ∀ e, (items' e).labels = (items e).labels := fun e => (same e).labels
  have hu : ∀ e, (items' e).domainUses = (items e).domainUses := fun e => (same e).domainUses
  have ht : ∀ e, (items' e).transitions = (items e).transitions := fun e => (same e).transitions
  simp only [askedRadii, hl, hu, ht]

end KeptItems

/-! ### Small rooms -/

section Rooms

variable {T : Type}

/-- Inside every ordinary room lies one which fits given demands for finitely many cores and whose larger box has its closure in a
given neighbourhood of the ordinary point. Source: `03-separation.tex:91–112`; `04-calculus.tex:46–57`. -/
theorem exists_room_within (cores : List (PacketCore T F n b)) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    {U : Set (ComplexSpace n)} (opened : IsOpen U) (germ : (fun j => (b j : ℂ)) ∈ U) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ room.smaller ∧ small.larger ⊆ room.larger ∧ closure small.larger ⊆ U ∧
      ∀ K ∈ cores, FitsAll K small R := by
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  obtain ⟨Q₁, inside₁, within₁, -⟩ := room.bounded_refinement_within U opened germ
  obtain ⟨Q₂, inside₂, -, -⟩ := Q₁.bounded_refinement_within U opened germ
  have fitting : ∀ cores : List (PacketCore T F n b), ∃ small : OrdinaryRoom n b, small.smaller ⊆ Q₂.smaller ∧
      small.larger ⊆ Q₂.larger ∧ ∀ K ∈ cores, FitsAll K small R := by
    intro cores
    induction cores with
    | nil => exact ⟨Q₂, subset_rfl, subset_rfl, fun K h => (List.not_mem_nil h).elim⟩
    | cons K cores ih =>
      obtain ⟨mid, s₁, l₁, fit⟩ := ih
      obtain ⟨small, s₂, l₂, fitK⟩ := exists_fittingRoom K R mid
      refine ⟨small, s₂.trans s₁, l₂.trans l₁, fun K' h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact fitK
      · exact (fit K' h).demands (closure_mono l₂) subset_rfl (fun _ h => h) fun _ h => h
  obtain ⟨small, s, l, fit⟩ := fitting cores
  have larger : small.larger ⊆ Q₁.smaller := l.trans inside₂
  refine ⟨small, (wide small).trans (larger.trans ((wide Q₁).trans inside₁)),
    larger.trans ((wide Q₁).trans (inside₁.trans (wide room))), ?_, fit⟩
  exact (closure_mono larger).trans (Q₁.closure_inside.trans within₁)

/-- Real points of a small complex ball about the ordinary point lie in a real ball of the same radius. -/
theorem real_mem_ball {t : Space n} {ε : ℝ} (positive : 0 < ε) (h : (fun j => (t j : ℂ)) ∈ Metric.ball (fun j => (b j : ℂ)) ε) :
    t ∈ Metric.ball b ε := by
  rw [Metric.mem_ball] at h ⊢
  refine (dist_pi_lt_iff positive).mpr fun j => ?_
  have hj := (dist_le_pi_dist (fun j => (t j : ℂ)) (fun j => (b j : ℂ)) j).trans_lt h
  have same : dist ((t j : ℂ)) ((b j : ℂ)) = dist (t j) (b j) := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]
  rwa [same] at hj

end Rooms

/-! ### Requests which an old answer pays -/

section Answers

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- Real inputs whose image on the graph is good for the old answer at a detuning, band by band. The good sets of the
old answer read no lift.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
def solvedGood (a : A₀.Answer) (δ : ℝ) : (Bool → Fin m → G.Lift) → Option (Fin m) → Set (Space (n + k)) :=
  fun _ o => {y | realOrdinaryGraphInput y (branch y) ∈ (A₀.good a).sets δ o}

variable (G) in
/-- The numerical controls of a new request which follow those of the old answer. The safe intervals follow as well, and the
windows of the collars are those of the old answer: the new columns are read on the windows of the old ones.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:36–77,795–855`. -/
structure FollowsControls (near : Set (ComplexSpace n)) (O : PacketRequest m (n + q) k (Fin.append b u)) (side : ℝ) (jets : ℕ)
    (c : PacketRequest m n k b) : Prop extends TrialControls G near O side jets c where
  safe : 3 * O.safeIntervalLength ≤ c.safeIntervalLength
  collar : c.collarWindowConstant = O.collarWindowConstant

/-- The old answer contains the old demand and its numerical controls. -/
structure Contains (O : ListRequest m (n + q) k v (Fin.append b u)) (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (reads : Set (Fin v)) (level : ℕ) (powers : List ℕ) : Prop where
  demands : ∀ x ∈ reads, DemandsIn (need x) (O.items x)
  side : (level : ℝ) ≤ O.controls.minimumSideWeight
  jet : level ≤ O.controls.jetOrder
  taylor : level ≤ O.controls.taylorOrder
  buffers : ∀ p ∈ powers, p ∈ O.controls.angularBufferPowers

/-- The estimates of the solved members in one neighbourhood of the ordinary point. The growth constants and the kept items come first.
Then every finite demand of some members has a finite old demand with kept items only. Every old answer which contains it replies, at the good inputs of the old answer, for all new
controls which follow it. Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–313,407–429,943–1105`. -/
structure SolvedEstimates (near : Set (ComplexSpace n)) (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v) : Prop where
  shape : ∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q'
  pay : ∀ (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)),
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
      (∀ x, kept.Holds items part x (need x)) ∧
      ∀ B : ℕ, ∃ jets : ℕ, ∀ a : A₀.Answer, A₀.On a univ → Contains (A₀.working a) need univ level powers →
        (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a).controls side jets c →
          ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v), range index ⊆ part →
          ∀ (closed : ∀ e, ClosedItems (X.atom lists (index e)).core (items (index e)))
            (_ : ∀ e, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists (index e)).core.ordinaryDomain)
            (_ : ∀ e, OrdinaryRoomFits (X.atom lists (index e)).core (PacketRequest.empty c.ordinary)
              { c.withItems (items (index e)) with ordinaryDomainRequirements := [] })
            (_ : ∀ e, BackgroundRoomFits (X.atom lists (index e)).core (PacketRequest.empty c.ordinary)
              (c.withItems (items (index e))))
            (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
            ∀ seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (items (index e))).test i),
              (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
              ListReply (⟨c, fun e => items (index e)⟩ : ListRequest m n k (w + 1) b) A (fun e => X.atom lists (index e))
                (fun e => (closed e).cuts c) seed (fun e => g' (index e)) (solvedGood A₀ branch a δ)

/-- The sweeps of the old answers pass to the solved chart: for every old answer, sweeps of the solved chart over the
same index whose values are those of the old sweeps at the images on the graph, with the old owners and lattices. Their
neighbourhood and number of jets are those of the solved chart, fixed with the answer.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:101–127`. -/
def SolvedColumns : Prop :=
  ∀ a : A₀.Answer, ∃ S : CurveSweeps V'.chart (A₀.good a).index,
    (∀ c y, S.value c y = (A₀.good a).sweeps.value c (realOrdinaryGraphInput y (branch y))) ∧
    S.owner = (A₀.good a).sweeps.owner ∧ S.offset = (A₀.good a).sweeps.offset ∧ S.period = (A₀.good a).sweeps.period

/-- The good sets of the passed sweeps are the solved good sets. -/
theorem solvedSweeps_sets {a : A₀.Answer} {S : CurveSweeps V'.chart (A₀.good a).index}
    (value : ∀ c y, S.value c y = (A₀.good a).sweeps.value c (realOrdinaryGraphInput y (branch y)))
    (owner : S.owner = (A₀.good a).sweeps.owner) (offset : S.offset = (A₀.good a).sweeps.offset)
    (period : S.period = (A₀.good a).sweeps.period) (δ : ℝ) (l : Bool → Fin m → G.Lift) (o : Option (Fin m)) :
    (⟨(A₀.good a).index, (A₀.good a).finite, S⟩ : GoodSweeps V'.chart).sets δ o = solvedGood A₀ branch a δ l o := by
  ext y
  cases o <;> simp only [GoodSweeps.sets, CurveSweeps.SafeFor, solvedGood, mem_setOf_eq, value, owner, offset, period]

variable (g' : Fin v → PacketRequest m n k b → ℝ) (lists : Fin v → ItemDomainLists m n b) (near : Set (ComplexSpace n))
  (kept : KeptItems m v)

/-- The selected old answer, working controls and fitted cuts of a
solved list. Its ordinary and later requests use only these data. -/
structure SolvedAnswerPlan where
  old : A₀.Answer
  on : A₀.On old univ
  working : ListRequest m n k v b
  part : Set (Fin v)
  closed : ∀ e ∈ part, ClosedItems (X.atom lists e).core (working.items e)
  ordinary : ∀ e ∈ part, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ working.controls.ordinary.larger →
    t ∈ (X.atom lists e).core.ordinaryDomain
  fits : ∀ e ∈ part, OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty working.controls.ordinary)
    { working.member e with ordinaryDomainRequirements := [] }
  roomIn : ∀ e ∈ part, RoomInRequirements (working.member e)
  side : ℝ
  jets : ℕ
  follows : FollowsControls G near (A₀.working old).controls side jets working.controls
  joins : (A₀.working old).controls.retainedJoins = working.controls.retainedJoins
  asked : ∀ x I, kept.Asked working.items part x I → I.In ((A₀.working old).items x)

/-- An answered request of the solved list: an old answer at all old members, new requests at some members whose items are closed, in
an ordinary room inside the solved cores which fits the items, with numerical controls which follow those of the old answer and keep its
selected joins, an old answer whose members contain the kept items which the new items ask, and the reply of the solved members at
these requests. Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:34–77,280–313`. -/
structure SolvedAnswer where
  old : A₀.Answer
  on : A₀.On old univ
  working : ListRequest m n k v b
  part : Set (Fin v)
  closed : ∀ e ∈ part, ClosedItems (X.atom lists e).core (working.items e)
  ordinary : ∀ e ∈ part, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ working.controls.ordinary.larger →
    t ∈ (X.atom lists e).core.ordinaryDomain
  fits : ∀ e ∈ part, OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty working.controls.ordinary)
    { working.member e with ordinaryDomainRequirements := [] }
  roomIn : ∀ e ∈ part, RoomInRequirements (working.member e)
  side : ℝ
  jets : ℕ
  follows : FollowsControls G near (A₀.working old).controls side jets working.controls
  joins : (A₀.working old).controls.retainedJoins = working.controls.retainedJoins
  asked : ∀ x I, kept.Asked working.items part x I → I.In ((A₀.working old).items x)
  reply : ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (sub : range index ⊆ part) (ι : Type)
    (A : ControlledPacketTests F b working.controls ι), A.InAngularRooms → V'.carrier.Carries A →
    ∀ seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply (working.select index) A (fun e => X.atom lists (index e))
        (fun e => (closed (index e) (sub (mem_range_self e))).cuts working.controls) seed (fun e => g' (index e))
        (solvedGood A₀ branch old δ)

/-- Read the planning data of an ordinary solved answer. -/
def SolvedAnswer.plan (answer : SolvedAnswer A₀ X V' branch g' lists near kept) :
    SolvedAnswerPlan A₀ X lists near kept where
  old := answer.old
  on := answer.on
  working := answer.working
  part := answer.part
  closed := answer.closed
  ordinary := answer.ordinary
  fits := answer.fits
  roomIn := answer.roomIn
  side := answer.side
  jets := answer.jets
  follows := answer.follows
  joins := answer.joins
  asked := answer.asked

end Answers

/-! ### The answers -/

section Main

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- An answer of the solved list from the estimates: for some items the old demand comes first; an old answer which contains it gives
the numerical controls, and every new request which follows them at closed items, in a room inside the solved cores which fits them, is
answered. Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:34–77,280–313`. -/
theorem exists_solvedAnswer {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (lists : Fin v → ItemDomainLists m n b)
    (background : ∀ (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary) (c.withItems Wi))
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ), (∀ x, kept.Holds items part x (need x)) ∧
      ∀ B : ℕ, ∃ jets : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c →
          ∀ (closed : ∀ e ∈ part, ClosedItems (X.atom lists e).core (items e))
            (_ : ∀ e ∈ part, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists e).core.ordinaryDomain)
            (_ : ∀ e ∈ part, OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items part x I → I.In ((A₀.working a₀).items x)),
          ∃ a : SolvedAnswer A₀ X V' branch g' lists near kept, a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part := by
  obtain ⟨need, level, powers, holds, pay⟩ := estimates.pay items part
  refine ⟨need, level, powers, holds, fun B => ?_⟩
  obtain ⟨jets, payB⟩ := pay B
  refine ⟨jets, fun a₀ on contains orderJ orderT => ?_⟩
  obtain ⟨side, reply⟩ := payB a₀ on contains orderJ orderT
  refine ⟨side, fun c follows closed ordinary fits roomIn onU joins asked => ⟨
    { old := a₀
      on := onU
      working := ⟨c, items⟩
      part := part
      closed := closed
      ordinary := ordinary
      fits := fits
      roomIn := roomIn
      side := side
      jets := jets
      follows := follows
      joins := joins
      asked := asked
      reply := fun index sub ι A rooms carries seed lifts δ hδ => reply c follows lists index sub
        (fun e => closed (index e) (sub (mem_range_self e))) (fun e => ordinary (index e) (sub (mem_range_self e)))
        (fun e => fits (index e) (sub (mem_range_self e)))
        (fun e => background (index e) c (items (index e)) (fits (index e) (sub (mem_range_self e)))) ι A rooms carries seed lifts δ hδ }, rfl, rfl, rfl⟩⟩

/-- The demands of two requests which agree before the ceiling of the angles are the same at any controls. -/
theorem withItems_eq_of_before {R₁ R₂ : PacketRequest m n k b} (h : R₁.SameBeforeCeiling R₂)
    (Q : PacketRequest m n k b) : Q.withItems R₁ = Q.withItems R₂ := by
  cases R₁
  cases R₂
  obtain ⟨labels, -, uses, words, transitions, normalizations, -, -, -, -, -, -, named⟩ := h
  dsimp only at labels uses words transitions normalizations named
  subst labels uses words transitions normalizations named
  rfl

/-- Every request of the solved list has a ceiling of the angles; every request with the same items has a room; and every request
which agrees with it before the ceiling and whose retained angles lie below the ceiling has an answer of all members at one later
request whose larger box contains the room. The ceiling is a quarter of that of the old list for the old request of the items,
which the solved list asks at four times the angles.
Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:34–77,128–134,494–537`. -/
theorem solved_initial_reserved_of_build [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    {kept : KeptItems m v}
    (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → A₀.Answer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v))
    (build : ∀ items : Fin v → PacketRequest m n k b,
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
        (∀ x, kept.Holds items univ x (need x)) ∧
        ∀ B : ℕ, ∃ jets : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
          (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
          ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c →
            ∀ (closed : ∀ e ∈ (univ : Set (Fin v)), ClosedItems (X.atom lists e).core (items e))
              (_ : ∀ e ∈ (univ : Set (Fin v)), ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
                t ∈ (X.atom lists e).core.ordinaryDomain)
              (_ : ∀ e ∈ (univ : Set (Fin v)), OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
                { c.withItems (items e) with ordinaryDomainRequirements := [] })
              (_ : ∀ e ∈ (univ : Set (Fin v)), RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
              (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
              (_ : ∀ x I, kept.Asked items univ x I → I.In ((A₀.working a₀).items x)),
            ∃ a : Answer, oldOf a = a₀ ∧ workingOf a = ⟨c, items⟩ ∧ partOf a = univ)
    (reserve : PacketRequest m (n + q) k (Fin.append b u) → ℝ) (nonnegative : ∀ Q, 0 ≤ reserve Q)
    (R : PacketRequest m n k b) : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧ (fun j => (b j : ℂ)) ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b, ∃ oldClass : PacketRequest m (n + q) k (Fin.append b u),
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
        (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧ (workingOf a).controls.backstep = R'.backstep ∧
          R'.backstep + reserve oldClass < (A₀.working (oldOf a)).controls.backstep ∧
          oldClass.SameBeforeCeiling ((A₀.working (oldOf a)).member 0) ∧ (A₀.working (oldOf a)).controls.safeIntervalLength ≤ 1 := by
  classical
  let L : Fin v → PacketCore G.Lift F n b := fun e => (X.atom lists e).core
  let items (R' : PacketRequest m n k b) : Fin v → PacketRequest m n k b := fun _ => closeDemands L R'
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  -- the old request before the numerical controls
  let R₀ : PacketRequest m (n + q) k (Fin.append b u) :=
    { labels := Finset.univ.biUnion fun x => kept.askedLabels (items R) univ x
      retainedJoins := R.retainedJoins
      domainUses := (List.finRange v).flatMap fun x => kept.askedUses (items R) univ x
      minimumSideWeight := 1
      minimumSideWeight_positive := one_pos
      maximumJoinEpsilon := fun _ => 1
      maximumJoinEpsilon_positive := fun _ => one_pos
      derivatives := ∅
      derivatives_sublist := SublistClosed.empty
      transitions := (List.finRange v).flatMap fun x => kept.askedTransitions (items R) univ x
      normalizations := ∅
      jetOrder := 0
      taylorOrder := 0
      backstep := 1
      backstep_positive := one_pos
      angularBufferPowers := []
      safeIntervalLength := 1
      safeIntervalLength_positive := one_pos
      collarWindowConstant := 1
      collarWindowConstant_positive := one_pos
      ordinary := concentricRoom (Fin.append b u) one_pos
      ordinaryDomainRequirements := ((List.finRange v).flatMap fun x => kept.askedRadii (items R) univ x).map
        (Metric.ball (germPoint b u)) }
  obtain ⟨ceiling₀, ceiling₀0, serve₀⟩ := A₀.initial R₀
  refine ⟨fun j => ceiling₀ j / 4, fun j => by have := ceiling₀0 j; positivity, fun Rw sameW => ?_⟩
  have sameItems (e : Fin v) : (items R e).SameItems (items Rw e) := closeDemands_items L sameW
  obtain ⟨need, level, powers, holds, pay⟩ := build (items Rw)
  -- the old request at the numerical controls
  let words : Finset (List (ComplexDerivativeSlot ((n + q) + k))) := Finset.univ.biUnion fun x => (need x).derivatives
  have words_sublist : SublistClosed words := fun w hw w' sub => by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, (need x).derivatives_sublist w hx w' sub⟩
  let R₀w : PacketRequest m (n + q) k (Fin.append b u) :=
    { R₀ with
      derivatives := words
      derivatives_sublist := words_sublist
      minimumSideWeight := max 1 level
      minimumSideWeight_positive := lt_max_of_lt_left one_pos
      maximumJoinEpsilon := fun j => 4 * Rw.maximumJoinEpsilon j
      maximumJoinEpsilon_positive := fun j => by have := Rw.maximumJoinEpsilon_positive j; positivity
      jetOrder := level
      taylorOrder := level
      backstep := Rw.backstep + 1
      backstep_positive := by have := Rw.backstep_positive; linarith
      angularBufferPowers := powers
      safeIntervalLength := min 1 (Rw.safeIntervalLength / 3)
      safeIntervalLength_positive := lt_min one_pos (by have := Rw.safeIntervalLength_positive; positivity)
      collarWindowConstant := Rw.collarWindowConstant
      collarWindowConstant_positive := Rw.collarWindowConstant_positive }
  obtain ⟨room₀, opened₀, inside₀, bound₀, W₀', serve⟩ := serve₀ R₀w ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r, r0, ball₀⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b u) (8 * r) ⊆ room₀ := by
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp opened₀ _ inside₀
    exact ⟨ε / 16, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hε⟩
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp X.room.ordinary_open b X.room.ordinary_contains
  let U : Set (ComplexSpace n) := near ∩ (G.ordinary.complexDomain ∩ G.ordinary.complexInput ⁻¹' Metric.ball (germPoint b u) r) ∩
    Metric.ball (fun j => (b j : ℂ)) ε
  have openU : IsOpen U := (opened.inter (G.ordinary.complex_analytic.continuousOn.isOpen_inter_preimage G.ordinary.complex_open
    Metric.isOpen_ball)).inter Metric.isOpen_ball
  have germU : (fun j => (b j : ℂ)) ∈ U := by
    refine ⟨⟨contains, G.ordinary.complex_contains, ?_⟩, Metric.mem_ball_self ε0⟩
    show G.ordinary.complexInput (fun j => (b j : ℂ)) ∈ Metric.ball (germPoint b u) r
    rw [G.ordinary.reality b G.ordinary.real_contains, G.ordinary.real_base]
    exact Metric.mem_ball_self r0
  obtain ⟨small, smallS, smallL, smallIn⟩ := exists_roomInRequirements R R.ordinary
  obtain ⟨Ω, smaller, larger, closeU, fits⟩ := exists_room_within ((List.finRange v).map L) (closeDemands L R) small openU germU
  obtain ⟨jets, payB⟩ := pay bound₀
  let c₀ : PacketRequest m n k b :=
    { Rw with
      ordinary := Ω
      jetOrder := max Rw.jetOrder jets
      taylorOrder := max Rw.taylorOrder jets
      collarWindowConstant := W₀'.collarWindowConstant
      collarWindowConstant_positive := W₀'.collarWindowConstant_positive }
  refine ⟨Ω.larger, Ω.larger_open, wide Ω Ω.contains_germ, max (max Rw.jetOrder Rw.taylorOrder) jets,
    c₀.withItems (closeDemands L Rw), W₀', fun R' before below => ?_⟩
  have same : R.SameItems R' := sameW.trans before.sameItems
  -- the old request at the angles and the backstep of the new request
  let R₀' : PacketRequest m (n + q) k (Fin.append b u) :=
    { R₀w with
      maximumJoinEpsilon := fun j => 4 * R'.maximumJoinEpsilon j
      maximumJoinEpsilon_positive := fun j => by have := R'.maximumJoinEpsilon_positive j; positivity
      backstep := R'.backstep + reserve W₀' + 1
      backstep_positive := by linarith [R'.backstep_positive, nonnegative W₀'] }
  have angles₀ : ∀ j ∈ R₀'.retainedJoins, R₀'.maximumJoinEpsilon j ≤ ceiling₀ j := fun j hj => by
    have h := below j (show j ∈ R'.retainedJoins from same.retainedJoins.symm ▸ hj)
    show 4 * R'.maximumJoinEpsilon j ≤ ceiling₀ j
    linarith
  obtain ⟨a₀, W₀, on₀, members, later₀, joins₀, wide₀, ordJ₀, ordT₀, before₀⟩ :=
    serve R₀' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ angles₀
  let O := (A₀.working a₀).controls
  have later₀' := later_iff.mp later₀
  have refines₀ := refines_iff.mp later₀.1
  have controls₀ : ControlsIn R₀' O := by
    have h := refines₀.1
    rw [← members 0] at h
    exact ⟨h.joins, h.side, h.angle, h.jet, h.taylor, h.backstep, h.smaller, h.larger⟩
  have demands₀ (x : Fin v) : DemandsIn R₀' ((A₀.working a₀).items x) := by
    have h := refines₀.2
    rw [← members x] at h
    exact demands_of_member h
  have buffers₀ : ∀ p ∈ powers, p ∈ O.angularBufferPowers := by
    intro p hp
    have h := later₀'.1.buffers p hp
    rw [← members 0] at h
    exact h
  have interval : O.safeIntervalLength ≤ min 1 (R'.safeIntervalLength / 3) := by
    have h := later₀'.1.safe
    rw [← members 0] at h
    rw [before.safeIntervalLength]
    exact h
  have collar₀ : R'.collarWindowConstant ≤ O.collarWindowConstant := by
    have h := later₀'.1.collar
    rw [← members 0] at h
    rw [before.collarWindowConstant]
    exact h
  have collarW : O.collarWindowConstant = W₀'.collarWindowConstant := by
    have h := before₀.collarWindowConstant
    rw [← members 0] at h
    exact h
  have ceilings₀ : ∀ j ∈ R'.retainedJoins, 4 * R'.maximumJoinEpsilon j ≤ O.maximumJoinEpsilon j := by
    intro j hj
    have h := later₀'.1.ceilings j (show j ∈ R.retainedJoins from same.retainedJoins ▸ hj)
    rw [← members 0] at h
    exact h
  have room₀' : room₀ ⊆ O.ordinary.larger := by
    rw [← members 0] at wide₀
    exact wide₀
  have contains₀ : Contains (A₀.working a₀) need univ level powers := by
    refine ⟨fun x _ => ?_, (le_max_right _ _).trans controls₀.side, controls₀.jet, controls₀.taylor, buffers₀⟩
    have h := holds x
    have d := demands₀ x
    have asked := kept.asked_same sameItems univ x
    refine ⟨fun y hy => d.labels ?_, fun w hw => d.words (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hw⟩), fun y hy => d.uses y ?_,
      fun t ht => d.transitions t ?_, ?_, fun A hA => ?_⟩
    · obtain ⟨I, hI, hy'⟩ := h.labels y hy
      have h' := hI.sub.1 hy'
      rw [asked.1] at h'
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h'⟩
    · obtain ⟨I, hI, hy'⟩ := h.uses y hy
      have h' := hI.sub.2.1 y hy'
      rw [asked.2.1] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · obtain ⟨I, hI, ht'⟩ := h.transitions t ht
      have h' := hI.sub.2.2 t ht'
      rw [asked.2.2] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · rw [h.normalizations]
      exact Finset.empty_subset _
    · obtain ⟨I, hI, ρ, hρ, rfl⟩ := h.requirements A hA
      have h' := hI.sub_radii ρ hρ
      rw [kept.askedRadii_same sameItems] at h'
      exact d.named _ (List.mem_map.mpr ⟨ρ, List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩, rfl⟩)
  have orderJ₀ : (A₀.working a₀).controls.jetOrder ≤ bound₀ := by
    rw [← members 0] at ordJ₀
    exact ordJ₀
  have orderT₀ : (A₀.working a₀).controls.taylorOrder ≤ bound₀ := by
    rw [← members 0] at ordT₀
    exact ordT₀
  obtain ⟨side, answer⟩ := payB a₀ on₀ contains₀ orderJ₀ orderT₀
  -- the new controls
  let c : PacketRequest m n k b :=
    { R' with
      ordinary := Ω
      minimumSideWeight := max R'.minimumSideWeight side
      minimumSideWeight_positive := lt_max_of_lt_left R'.minimumSideWeight_positive
      maximumJoinEpsilon := fun j => if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
        else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)
      maximumJoinEpsilon_positive := fun j => by
        split_ifs
        · exact R'.maximumJoinEpsilon_positive j
        · exact lt_min (R'.maximumJoinEpsilon_positive j) (by have := O.maximumJoinEpsilon_positive j; positivity)
      jetOrder := max R'.jetOrder jets
      taylorOrder := max R'.taylorOrder jets
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive }
  have longer : R'.backstep + reserve W₀' < O.backstep := by
    have paid := controls₀.backstep
    change R'.backstep + reserve W₀' + 1 ≤ O.backstep at paid
    linarith
  have follows : FollowsControls G near O side jets c :=
    { side_le := le_max_right _ _
      ceilings := fun j => by
        show 4 * (if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
          else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)) ≤ O.maximumJoinEpsilon j
        split_ifs with hj
        · exact ceilings₀ j hj
        · have := min_le_right (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)
          linarith
      jets_le := le_max_right _ _
      taylor_le := le_max_right _ _
      backstep_lt := by
        show R'.backstep < O.backstep
        linarith [nonnegative W₀']
      close := closeU.trans fun z hz => hz.1.1
      room := ⟨r, r0, ball₀.trans room₀', fun t ht => ⟨(closeU ht).1.2.1, (closeU ht).1.2.2⟩⟩
      safe := by
        show 3 * O.safeIntervalLength ≤ R'.safeIntervalLength
        linarith [interval.trans (min_le_right _ _)]
      collar := rfl }
  have closed : ∀ e ∈ univ, ClosedItems (X.atom lists e).core (items Rw e) := fun e _ => by
    have h := (closeDemands_closed L Rw Rw.ordinary e).children
    exact ⟨h.main, h.background⟩
  have ordinary : ∀ e ∈ univ, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists e).core.ordinaryDomain :=
    fun e _ t ht => hε (real_mem_ball ε0 (closeU (subset_closure ht)).2)
  have fitsAll : ∀ e ∈ univ, OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items Rw e) with ordinaryDomainRequirements := [] } := fun e _ => by
    have h := fits (L e) (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
    have h' : FitsAll (L e) Ω (closeDemands L Rw) :=
      h.demands subset_rfl (sameItems e).labels.subset (fun y hy => (sameItems e).domainUses ▸ hy)
        fun t ht => (sameItems e).transitions ▸ ht
    exact h'.demands (R := c.withItems (items Rw e)) subset_rfl subset_rfl (fun _ hy => hy) fun _ ht => ht
  have roomIn : ∀ e ∈ univ, RoomInRequirements (c.withItems (items Rw e)) := fun e _ A hA hN => by
    have hA' : A ∈ Rw.ordinaryDomainRequirements := hA
    rw [sameW.ordinaryDomainRequirements] at hA'
    exact (closure_mono larger).trans (smallIn A hA' hN)
  have joinsO : O.retainedJoins = c.retainedJoins := by
    have h := joins₀
    rw [← members 0] at h
    exact h.trans same.retainedJoins.symm
  have askedO : ∀ x I, kept.Asked (items Rw) univ x I → I.In ((A₀.working a₀).items x) := fun x I hI => by
    obtain ⟨hl, hu, ht⟩ := hI.sub
    have asked := kept.asked_same sameItems univ x
    have d := demands₀ x
    refine ⟨fun y hy => d.labels ?_, fun y hy => d.uses y ?_, fun t ht' => d.transitions t ?_, fun ρ hρ => d.named _ ?_⟩
    · have h' := hl hy
      rw [asked.1] at h'
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h'⟩
    · have h' := hu y hy
      rw [asked.2.1] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · have h' := ht t ht'
      rw [asked.2.2] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · have h' := hI.sub_radii ρ hρ
      rw [kept.askedRadii_same sameItems] at h'
      exact List.mem_map.mpr ⟨ρ, List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩, rfl⟩
  obtain ⟨a, oldAnswer, working, part⟩ := answer c follows closed ordinary fitsAll roomIn on₀ joinsO askedO
  refine ⟨a, c.withItems (closeDemands L R'), part ▸ subset_rfl,
    fun e => by rw [working]; exact withItems_eq_of_before (closeDemands_before L before) c, ?_, rfl, subset_rfl, ?_, ?_, ?_,
    congrArg (fun Q => Q.controls.backstep) working, by rw [oldAnswer]; exact longer, ?_,
    by rw [oldAnswer]; exact interval.trans (min_le_left _ _)⟩
  · refine later_iff.mpr ⟨⟨⟨⟨subset_rfl, le_max_left _ _, fun j => ?_, le_max_left _ _, le_max_left _ _, le_rfl,
      (smaller.trans smallS).trans (same.ordinary ▸ subset_rfl), (larger.trans smallL).trans (same.ordinary ▸ subset_rfl)⟩, fun _ h => h, le_rfl,
      collar₀⟩,
      fun j hj => ?_⟩, ⟨⟨(demands_closeDemands L R').labels, (demands_closeDemands L R').words, (demands_closeDemands L R').uses,
        (demands_closeDemands L R').transitions, (demands_closeDemands L R').normalizations, (demands_closeDemands L R').named⟩,
        fun r present fresh => (fresh present).elim, fun t present _ => present⟩⟩
    · show (if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
        else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)) ≤ R'.maximumJoinEpsilon j
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · show R'.maximumJoinEpsilon j ≤ (if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
        else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4))
      rw [if_pos hj]
  · show max R'.jetOrder jets ≤ max (max Rw.jetOrder Rw.taylorOrder) jets
    rw [before.jetOrder]
    exact max_le_max (le_max_left _ _) le_rfl
  · show max R'.taylorOrder jets ≤ max (max Rw.jetOrder Rw.taylorOrder) jets
    rw [before.taylorOrder]
    exact max_le_max (le_max_right _ _) le_rfl
  · rw [← withItems_eq_of_before (closeDemands_before L before) c]
    refine ⟨rfl, before.retainedJoins, rfl, rfl, rfl, rfl, ?_, ?_, before.angularBufferPowers, before.safeIntervalLength,
      collarW, rfl, rfl⟩
    · show max R'.jetOrder jets = max Rw.jetOrder jets
      rw [before.jetOrder]
    · show max R'.taylorOrder jets = max Rw.taylorOrder jets
      rw [before.taylorOrder]
  · rw [oldAnswer]
    rw [← members 0] at before₀
    exact before₀

/-- The initial solved answer uses the ordinary list reply at its
selected reading request. -/
theorem solved_initial_reserved [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (lists : Fin v → ItemDomainLists m n b)
    (background : ∀ (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary) (c.withItems Wi))
    (reserve : PacketRequest m (n + q) k (Fin.append b u) → ℝ) (nonnegative : ∀ Q, 0 ≤ reserve Q)
    (R : PacketRequest m n k b) : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧ (fun j => (b j : ℂ)) ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b, ∃ oldClass : PacketRequest m (n + q) k (Fin.append b u),
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : SolvedAnswer A₀ X V' branch g' lists near kept) (W : PacketRequest m n k b), univ ⊆ a.part ∧
        (∀ e, a.working.member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧ a.working.controls.backstep = R'.backstep ∧
          R'.backstep + reserve oldClass < (A₀.working a.old).controls.backstep ∧
          oldClass.SameBeforeCeiling ((A₀.working a.old).member 0) ∧ (A₀.working a.old).controls.safeIntervalLength ≤ 1 :=
  solved_initial_reserved_of_build A₀ X opened contains lists
    (Answer := SolvedAnswer A₀ X V' branch g' lists near kept) (fun a => a.old) (fun a => a.working) (fun a => a.part)
    (fun items => exists_solvedAnswer A₀ X V' branch estimates lists background items univ) reserve nonnegative R

/-- The first solved answers satisfy the list's initial request clause. -/
theorem solved_initial [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (lists : Fin v → ItemDomainLists m n b)
    (background : ∀ (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary) (c.withItems Wi))
    (R : PacketRequest m n k b) : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧ (fun j => (b j : ℂ)) ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : SolvedAnswer A₀ X V' branch g' lists near kept) (W : PacketRequest m n k b), univ ⊆ a.part ∧
        (∀ e, a.working.member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W := by
  obtain ⟨ceiling, positive, select⟩ := solved_initial_reserved A₀ X V' branch opened contains estimates lists background (fun _ => 0) (fun _ => le_rfl) R
  refine ⟨ceiling, positive, fun Rw items => ?_⟩
  obtain ⟨room, openRoom, germ, bound, W₀, _, answer⟩ := select Rw items
  refine ⟨room, openRoom, germ, bound, W₀, fun R' same angles => ?_⟩
  obtain ⟨a, W, on, members, extension, joins, fits, jet, taylor, representative, _, _, _, _⟩ := answer R' same angles
  exact ⟨a, W, on, members, extension, joins, fits, jet, taylor, representative⟩

#print axioms solved_initial_reserved_of_build
#print axioms solved_initial_reserved


end Main

end Hilbert16.CleanRoom.Series
