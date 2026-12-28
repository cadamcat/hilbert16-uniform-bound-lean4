import Hilbert16.Preparation.CellSubpartitions
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
/-!
# Analytic partitions subordinate to compatible finite covers

Selecting a compatible subset preserves its original cells. If the
original partition is also compatible with a finite cover of that subset,
each selected cell lies in one cover member.
-/

namespace Hilbert16.Preparation

open Set

/-- A compatible finite cover gives a subordinate selected partition,
with the original cell identities and count bound retained. -/
theorem AnalyticCellPartition.exists_subordinate_partition_of_compatible_cover
    {n c : ℕ} {S U : Set (Space n)} (D : AnalyticCellPartition U)
    (A : Fin c → Set (Space n)) (hSU : S ⊆ U)
    (hScompat : ∀ i, D.cell i ⊆ S ∨ Disjoint (D.cell i) S)
    (hcover : ∀ x, x ∈ S ↔ ∃ j, x ∈ A j)
    (hAcompat : ∀ i j, D.cell i ⊆ A j ∨ Disjoint (D.cell i) (A j)) :
    ∃ (E : AnalyticCellPartition S) (e : Fin E.count ↪ Fin D.count)
      (j : Fin E.count → Fin c),
      E.count ≤ D.count ∧ (∀ k, E.cell k = D.cell (e k)) ∧
      ∀ k, E.cell k ⊆ A (j k) := by
  classical
  obtain ⟨E, e, hcount, hcell⟩ := D.exists_subpartition_of_compatible hSU hScompat
  have hsub (k : Fin E.count) : ∃ j, E.cell k ⊆ A j := by
    obtain ⟨x, hx⟩ := (E.analyticCell k).nonempty
    obtain ⟨j, hj⟩ := (hcover x).mp ((E.cover x).mpr ⟨k, hx⟩)
    refine ⟨j, ?_⟩
    rw [hcell k]
    rcases hAcompat (e k) j with hA | hdisjoint
    · exact hA
    · have hxD : x ∈ D.cell (e k) := by
        rw [← hcell k]
        exact hx
      exact False.elim (hdisjoint.notMem_of_mem_left hxD hj)
  choose j hj using hsub
  exact ⟨E, e, j, hcount, hcell, hj⟩

end Hilbert16.Preparation
