import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
/-! # The labels which a request of a solved member reads

The labels of the main atlas which a request reads are its labels, the labels of its owned uses, and the parents and the children of the
canonical truncations of its transitions; those of the backgrounds are the labels of its owned uses, the zero prefixes, and the parents and the
children of the truncations of the background trees at the prefixes of its transitions and at the zero prefix. Both are finite.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/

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

end Hilbert16.CleanRoom.Series
