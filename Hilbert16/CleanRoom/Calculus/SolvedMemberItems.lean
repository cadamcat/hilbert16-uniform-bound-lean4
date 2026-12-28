import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # The old items of a solved member

The old items of a new member are fixed before its items: those which pay its joins, with the old items which the nodes read for them,
some fixed items, and the items which cover the zero prefixes of the backgrounds; for a transition those which pay it at the integer
ceiling of its budget, with what the nodes read for them and the items which cover the labels of its truncations there; for a label or
a use the items which cover its label. The old items of finitely many items of the member then cover every label the member reads, and
contain the labels which the nodes of its bands read.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,1009–1093`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- A transition at the integer ceiling of its budget. -/
def ceilOf (t : TransitionRequest m) : TransitionRequest m := { t with budget := (⌈t.budget⌉₊ : ℝ) }

theorem ceilOf_ceilOf (t : TransitionRequest m) : ceilOf (ceilOf t) = ceilOf t := by
  simp only [ceilOf, Nat.ceil_natCast]

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))

local notation "series" => seriesCore G D path C clean hC inside marks

open Classical in
/-- The labels of the main atlas which a transition reads: its parent and the children of its canonical truncation. -/
def transitionMainLabels (t : TransitionRequest m) : Finset (Bool × PacketLabel m) :=
  insert (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m))
    ((sourcePrefixTruncation (series).tree t.sign t.band t.prefixValues t.budget).terms.image
      fun a => (t.sign, PacketLabel.child t.band t.prefixValues a))

open Classical in
/-- The labels of the backgrounds which a transition reads: its parent and the children of the canonical truncations of the
background trees at its prefix and at the zero prefix. -/
def transitionBackLabels (t : TransitionRequest m) : Finset (Bool × PacketLabel m) :=
  insert (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) (Finset.univ.biUnion fun l : Fin m =>
    ((sourcePrefixTruncation ((series).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget).terms.image
      fun a => (t.sign, PacketLabel.child t.band t.prefixValues a)) ∪
    ((sourcePrefixTruncation ((series).backgroundAtlas l).tree t.sign t.band 0 t.budget).terms.image
      fun a => (t.sign, PacketLabel.child t.band 0 a)))

variable (keptJ : Finset (OldItem m q)) (kept : TransitionRequest m → Finset (OldItem m q))
  (ceil : ∀ t, kept t = kept (ceilOf t)) (τm : Bool × PacketLabel m → Finset (OldItem m q))
  (τb : Fin m → Bool × PacketLabel m → Finset (OldItem m q)) (extras : Bool × Fin m → Finset (OldItem m q) → Finset (OldItem m q))
  (fixed : Finset (OldItem m q))

open Classical in
/-- The items which cover a label in all backgrounds. -/
def backCover (y : Bool × PacketLabel m) : Finset (OldItem m q) := Finset.univ.biUnion fun l => τb l y

open Classical in
/-- The old items of a transition, at the integer ceiling of its budget. -/
def transitionOldItems (t : TransitionRequest m) : Finset (OldItem m q) :=
  kept t ∪ extras (t.sign, t.band) (kept t) ∪ (transitionMainLabels D path C clean hC inside marks t).biUnion τm ∪
    (transitionBackLabels D path C clean hC inside marks t).biUnion (backCover τb)

open Classical in
/-- The old items of a solved member, fixed before its items. -/
def memberOldItems : OldItemsOf m q where
  base := keptJ ∪ Finset.univ.biUnion (fun owner => extras owner keptJ) ∪ fixed ∪
    (Finset.univ.image fun y : Bool × Fin m => (y.1, (⟨y.2.castSucc, 0⟩ : PacketLabel m))).biUnion (backCover τb)
  transition t := transitionOldItems D path C clean hC inside marks kept τm τb extras (ceilOf t)
  label y := τm y ∪ backCover τb y
  use w := τm (w.sign, memberUseLabel w) ∪ backCover τb (w.sign, memberUseLabel w)
  transition_ceil t := by
    show transitionOldItems D path C clean hC inside marks kept τm τb extras (ceilOf t) =
      transitionOldItems D path C clean hC inside marks kept τm τb extras (ceilOf (ceilOf t))
    rw [ceilOf_ceilOf]

variable {keptJ kept τm τb extras fixed}

theorem mem_all_base {Wi : PacketRequest m n k b} {o : OldItem m q}
    (h : o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).base) :
    o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).all Wi := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

theorem mem_all_transition {Wi : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ Wi.transitions) {o : OldItem m q}
    (h : o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).transition t) :
    o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).all Wi := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, h⟩)))

theorem mem_all_label {Wi : PacketRequest m n k b} {y : Bool × PacketLabel m} (hy : y ∈ Wi.labels) {o : OldItem m q}
    (h : o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).label y) :
    o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).all Wi := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, h⟩))

theorem mem_all_use {Wi : PacketRequest m n k b} {w : PacketDomainUse m} (hw : w ∈ Wi.domainUses) {o : OldItem m q}
    (h : o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).use w) :
    o ∈ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).all Wi := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw, h⟩)

include ceil in
/-- The kept items of a transition are among its old items. -/
theorem kept_subset_transition (t : TransitionRequest m) :
    kept t ∪ extras (t.sign, t.band) (kept t) ⊆ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).transition t := by
  classical
  intro o ho
  show o ∈ transitionOldItems D path C clean hC inside marks kept τm τb extras (ceilOf t)
  unfold transitionOldItems
  rw [← ceil t]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ ho)

variable (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

/-- The old items of the items of a member cover every label of its main atlas which it reads. -/
theorem cover_main {c Wi : PacketRequest m n k b} {y : Bool × PacketLabel m}
    (hy : y ∈ mainLabelsOf D path C clean hC inside marks tag direction lists (c.withItems Wi)) :
    τm y ⊆ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).all Wi := by
  classical
  intro o ho
  rcases Finset.mem_union.mp hy with hy | hy
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact mem_all_label D path C clean hC inside marks hy (Finset.mem_union_left _ ho)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact mem_all_use D path C clean hC inside marks hw (Finset.mem_union_left _ ho)
  · obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
    refine mem_all_transition D path C clean hC inside marks ht ?_
    show o ∈ transitionOldItems D path C clean hC inside marks kept τm τb extras (ceilOf t)
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, ?_, ho⟩))
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, sourceTerms_subset_ceil _ _ _ _ _ (Finset.mem_toList.mp ha), rfl⟩)

/-- The old items of the items of a member cover every label of its backgrounds which it reads. -/
theorem cover_back {c Wi : PacketRequest m n k b} {y : Bool × PacketLabel m}
    (hy : y ∈ backLabelsOf D path C clean hC inside marks tag direction lists (c.withItems Wi)) :
    backCover τb y ⊆ (memberOldItems D path C clean hC inside marks keptJ kept τm τb extras fixed).all Wi := by
  classical
  intro o ho
  rcases Finset.mem_union.mp hy with hy | hy
  · rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact mem_all_use D path C clean hC inside marks hw (Finset.mem_union_right _ ho)
    · exact mem_all_base D path C clean hC inside marks (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, ho⟩))
  · obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
    refine mem_all_transition D path C clean hC inside marks ht ?_
    show o ∈ transitionOldItems D path C clean hC inside marks kept τm τb extras (ceilOf t)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, ?_, ho⟩)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · obtain ⟨l, -, hy⟩ := List.mem_flatMap.mp hy
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ?_⟩)
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, sourceTerms_subset_ceil _ _ _ _ _ (Finset.mem_toList.mp ha), rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, sourceTerms_subset_ceil _ _ _ _ _ (Finset.mem_toList.mp ha), rfl⟩)

#print axioms cover_main
#print axioms cover_back

end Core

end Hilbert16.CleanRoom.Series
