import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
/-! # The answers of a solved list

An old list which contains the equations of a regular square has answered requests. The solved scalars, with their
re-expanded coefficients, are answered over a served chart of the graph. An answer of the solved list is an old answer for
its members and for all equations, with a new finite request which the old one pays. The growth constants and the old
transitions which pay a new transition are chosen first; the latter do not depend on the derivatives which are asked. So a
later request at a selected join asks no new old transition there.
Source: `03-separation.tex:91–205,1107–1115`; `04-calculus.tex:34–77,95–158,210–241,280–313,407–429,943–1105`. -/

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

variable (g' : Fin v → PacketRequest m n k b → ℝ) (lists : Fin v → ItemDomainLists m n b) (near : Set (ComplexSpace n))
  (kept : KeptItems m v)

end Answers

/-! ### The answers -/

section Main

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- The demands of two requests which agree before the ceiling of the angles are the same at any controls. -/
theorem withItems_eq_of_before {R₁ R₂ : PacketRequest m n k b} (h : R₁.SameBeforeCeiling R₂)
    (Q : PacketRequest m n k b) : Q.withItems R₁ = Q.withItems R₂ := by
  cases R₁
  cases R₂
  obtain ⟨labels, -, uses, words, transitions, normalizations, -, -, -, -, -, -, named⟩ := h
  dsimp only at labels uses words transitions normalizations named
  subst labels uses words transitions normalizations named
  rfl

end Main

end Hilbert16.CleanRoom.Series
