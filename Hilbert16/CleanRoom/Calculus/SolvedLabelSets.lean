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
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
/-! # The labels which a request of a solved member reads

The labels of the main atlas which a request reads are its labels, the labels of its owned uses, and the parents and the children of the
canonical truncations of its transitions; those of the backgrounds are the labels of its owned uses, the zero prefixes, and the parents and the
children of the truncations of the background trees at the prefixes of its transitions and at the zero prefix. Both are finite.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

open Classical in
/-- Only owned uses are evaluated. An entry without an owner in its
label's allowed region contributes only the fixed zero label on the
given band. Source: `04-calculus.tex:95–109,141–158`. -/
def memberUseLabel (w : PacketDomainUse m) : PacketLabel m :=
  if w.Owned then w.label else ⟨w.owner.castSucc, 0⟩

theorem memberUseLabel_owned {w : PacketDomainUse m} (h : w.Owned) :
    memberUseLabel w = w.label := ite_eq_left h

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

open Classical in
/-- The labels of the main atlas which a request reads: its labels, the labels of its owned uses, and the parents and the children of the
canonical truncations of its transitions. -/
def mainLabelsOf (W : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  W.labels ∪ (W.domainUses.map fun v => (v.sign, memberUseLabel v)).toFinset ∪
    (W.transitions.flatMap fun t => (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ::
      ((sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget).terms.toList.map
        fun a => (t.sign, PacketLabel.child t.band t.prefixValues a))).toFinset

open Classical in
/-- The labels of the backgrounds which a request reads: the labels of its owned uses, the zero prefixes, and the parents and the children of
the canonical truncations of the background trees at the prefixes of its transitions and at the zero prefix. -/
def backLabelsOf (W : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (W.domainUses.map fun v => (v.sign, memberUseLabel v)).toFinset ∪
    (Finset.univ.image fun y : Bool × Fin m => (y.1, (⟨y.2.castSucc, 0⟩ : PacketLabel m))) ∪
    (W.transitions.flatMap fun t => (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ::
      ((List.finRange m).flatMap fun l =>
        ((sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget).terms.toList.map
          fun a => (t.sign, PacketLabel.child t.band t.prefixValues a)) ++
        ((sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band 0 t.budget).terms.toList.map
          fun a => (t.sign, PacketLabel.child t.band 0 a)))).toFinset

/-- The raw labels of a smaller finite request are among those of the larger one. -/
theorem mainLabelsOf_subset {Q W : PacketRequest m n k b} (labels : Q.labels ⊆ W.labels)
    (uses : ∀ a ∈ Q.domainUses, a ∈ W.domainUses) (steps : ∀ t ∈ Q.transitions, t ∈ W.transitions) :
    mainLabelsOf D path C clean hC inside marks tag direction lists Q ⊆
      mainLabelsOf D path C clean hC inside marks tag direction lists W := by
  classical
  intro y hy
  unfold mainLabelsOf at hy ⊢
  rcases Finset.mem_union.mp hy with read | step
  · rcases Finset.mem_union.mp read with labeled | used
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (labels labeled))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, uses v hv, rfl⟩)))
  · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp step)
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, steps t ht, child⟩))

/-- The background labels of a smaller finite request are among those of the larger one. -/
theorem backLabelsOf_subset {Q W : PacketRequest m n k b}
    (uses : ∀ a ∈ Q.domainUses, a ∈ W.domainUses) (steps : ∀ t ∈ Q.transitions, t ∈ W.transitions) :
    backLabelsOf D path C clean hC inside marks tag direction lists Q ⊆
      backLabelsOf D path C clean hC inside marks tag direction lists W := by
  classical
  intro y hy
  unfold backLabelsOf at hy ⊢
  rcases Finset.mem_union.mp hy with read | step
  · rcases Finset.mem_union.mp read with used | zero
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, uses v hv, rfl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ zero)
  · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp step)
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, steps t ht, child⟩))

/-- The labels which a request reads contain the labels of its transitions and all requested ones. -/
theorem labelsOf_sets (W : PacketRequest m n k b) :
    TransitionLabels D path C clean hC inside marks tag direction lists W
        (mainLabelsOf D path C clean hC inside marks tag direction lists W)
        (backLabelsOf D path C clean hC inside marks tag direction lists W) ∧
      LabelsOf W (mainLabelsOf D path C clean hC inside marks tag direction lists W)
        (backLabelsOf D path C clean hC inside marks tag direction lists W) := by
  classical
  refine ⟨⟨fun t ht => ?_, fun t ht a ha => ?_, fun t ht => ?_, fun t ht l a ha => ?_, fun t ht l a ha => ?_⟩,
    ⟨fun sign α h => ?_, fun v hv l _ owned => ?_, fun sign j => ?_⟩⟩
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons.mpr (Or.inl rfl)⟩))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons.mpr (Or.inr
      (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩))⟩))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons.mpr (Or.inl rfl)⟩))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_append_left _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)⟩))⟩))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_append_right _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)⟩))⟩))
  · rcases h with h | ⟨v, hv, -, hs, hl, owned⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · subst hs
      subst hl
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, by rw [memberUseLabel_owned owned]⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, by rw [memberUseLabel_owned owned]⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(sign, j), Finset.mem_univ _, rfl⟩))

end Core

#print axioms mainLabelsOf_subset
#print axioms backLabelsOf_subset
#print axioms labelsOf_sets

end Hilbert16.CleanRoom.Series
