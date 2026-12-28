import Mathlib.Data.Fintype.EquivFin
import Hilbert16.Preparation.Statements
/-!
# Selecting compatible analytic cells

A subset compatible with an analytic partition is the union of selected
cells. Selecting those cells preserves the cylindrical structure and
does not increase the number of cells.
-/

namespace Hilbert16.Preparation

open Set

/-- A compatible subset inherits a cell partition embedded in the original partition. -/
theorem AnalyticCellPartition.exists_subpartition_of_compatible
    {n : ℕ} {S U : Set (Space n)} (D : AnalyticCellPartition U)
    (hSU : S ⊆ U)
    (hcompat : ∀ i, D.cell i ⊆ S ∨ Disjoint (D.cell i) S) :
    ∃ (E : AnalyticCellPartition S) (e : Fin E.count ↪ Fin D.count),
      E.count ≤ D.count ∧ ∀ i, E.cell i = D.cell (e i) := by
  classical
  let I := {i : Fin D.count // D.cell i ⊆ S}
  let q : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let E : AnalyticCellPartition S :=
    { count := Fintype.card I
      cell := fun i => D.cell (q i).val
      analyticCell := fun i => D.analyticCell (q i).val
      definableCell := fun i => D.definableCell (q i).val
      cover := by
        intro x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := (D.cover x).mp (hSU hx)
          have hiS : D.cell i ⊆ S := by
            rcases hcompat i with hiS | hdisjoint
            · exact hiS
            · exact False.elim (hdisjoint.notMem_of_mem_left hi hx)
          refine ⟨q.symm ⟨i, hiS⟩, ?_⟩
          simpa only [q.apply_symm_apply] using hi
        · rintro ⟨i, hi⟩
          exact (q i).property hi
      disjoint := by
        intro i j hne
        apply D.disjoint
        intro heq
        exact hne (q.injective (Subtype.ext heq))
      cylindrical := fun m hm i j => D.cylindrical m hm (q i).val (q j).val }
  let e : Fin E.count ↪ Fin D.count :=
    { toFun := fun i => (q i).val
      inj' := fun _ _ heq => q.injective (Subtype.ext heq) }
  refine ⟨E, e, ?_, fun _ => rfl⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

end Hilbert16.Preparation
