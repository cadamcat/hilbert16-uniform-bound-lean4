import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.AffineInsertionShape
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.SingleResidualTrace
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LogarithmInsertion
/-! A new free child is introduced after its parent. The first
residual scale therefore remains the largest of all newly inserted
scales throughout the actual saturation. Source:
`02-flags.tex:159–188`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Set Hilbert16.Blueprint

variable {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}

namespace SingleResidualTrace

/-- The images of the old nodes outside the retained set remain
outside the image of that set. The earliest such node stays first. -/
theorem preservesFirst {E : RetainingExtension A} {start : Option (Fin k)}
    {last : Option (Fin E.freeCount)} (trace : SingleResidualTrace start E last) :
    ∀ (S : Set (Fin m)) (first : Fin m), ResidualGraph F S start → first ∉ S →
      (∀ j, j ∉ S → first ≤ j) →
      E.oldNode first ∉ E.oldNode '' S ∧
      ∀ j, j ∉ E.oldNode '' S → E.oldNode first ≤ j := by
  induction trace with
  | refl A start =>
    intro S first graph fresh least
    change first ∉ id '' S ∧ ∀ j, j ∉ id '' S → first ≤ j
    simpa only [Set.image_id] using And.intro fresh least
  | restrict A start s hs =>
    intro S first graph fresh least
    change first ∉ id '' S ∧ ∀ j, j ∉ id '' S → first ≤ j
    simpa only [Set.image_id] using And.intro fresh least
  | bounded I shape all =>
    intro S first graph fresh least
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi,eq⟩
      exact fresh (I.oldNode.injective eq ▸ hi)
    · intro j hj
      obtain ⟨i,rfl⟩ := all j
      exact I.oldNode.monotone (least i (fun hi => hj ⟨i,hi,rfl⟩))
  | @free m k n F A selected I shape child childFresh only =>
    intro S first graph fresh least
    have after : I.oldNode (F.freeNode selected) < I.signature.freeNode child := by
      have unit : |I.signature.coefficient (I.oldNode (F.freeNode selected)) (I.signature.freeNode child)| = 1 := by
        rcases shape with ⟨size,_,_,_,_⟩ | ⟨_,j,hfresh,_,unit,_⟩
        · have all : Function.Surjective I.oldNode := by
            have bij := (Fintype.bijective_iff_injective_and_card (⇑I.oldNode)).mpr
              ⟨I.oldNode.injective,by simp [size]⟩
            exact bij.2
          exact (childFresh (all _)).elim
        · rwa [← only j hfresh]
      by_contra h
      rw [I.signature.triangular _ _ (le_of_not_gt h),abs_zero] at unit
      norm_num at unit
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi,eq⟩
      exact fresh (I.oldNode.injective eq ▸ hi)
    · intro j hj
      by_cases old : j ∈ range I.oldNode
      · obtain ⟨i,rfl⟩ := old
        exact I.oldNode.monotone (least i (fun hi => hj ⟨i,hi,rfl⟩))
      · rw [only j old]
        exact (I.oldNode.monotone (graph.2.1 selected rfl first fresh)).trans after.le
  | @trans m k n F A E D start middle last before after ihBefore ihAfter =>
    intro S first graph fresh least
    obtain ⟨newFresh,newLeast⟩ := ihBefore S first graph fresh least
    have h := ihAfter (E.oldNode '' S) (E.oldNode first) (before.preservesGraph S graph) newFresh newLeast
    change D.oldNode (E.oldNode first) ∉ (fun x => D.oldNode (E.oldNode x)) '' S ∧
      ∀ j, j ∉ (fun x => D.oldNode (E.oldNode x)) '' S → D.oldNode (E.oldNode first) ≤ j
    rw [← Set.image_image]
    exact h

end SingleResidualTrace

#print axioms SingleResidualTrace.preservesFirst

end Hilbert16.FlagSequences
