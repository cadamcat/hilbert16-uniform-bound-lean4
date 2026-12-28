import Mathlib.Data.Fintype.EquivFin
import Hilbert16.Preparation.CellFibers
import Hilbert16.Preparation.Statements
/-!
# Uniformly finite families of fiber cells

Slicing a finite analytic cell partition leaves at most its original
number of cells. Selecting the analytic fibers removes the empty fibers
and preserves coverage and pairwise disjointness.
-/

namespace Hilbert16.Preparation

open Set

/-- Each parameter fiber has a disjoint analytic cell family with a uniform count bound. -/
theorem AnalyticCellPartition.exists_fixedParameters_cells
    {k n : ℕ} {S : Set (Space (k + n))}
    (D : AnalyticCellPartition S) (p : Space k) :
    ∃ (c : ℕ) (e : Fin c ↪ Fin D.count),
      c ≤ D.count ∧
      (∀ j, IsAnalyticCell {y : Space n | Fin.append p y ∈ D.cell (e j)}) ∧
      (∀ y : Space n, Fin.append p y ∈ S ↔
        ∃ j, Fin.append p y ∈ D.cell (e j)) ∧
      ∀ i j, i ≠ j →
        Disjoint {y : Space n | Fin.append p y ∈ D.cell (e i)}
          {y : Space n | Fin.append p y ∈ D.cell (e j)} := by
  classical
  let I := {i : Fin D.count //
    IsAnalyticCell {y : Space n | Fin.append p y ∈ D.cell i}}
  let q : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let e : Fin (Fintype.card I) ↪ Fin D.count :=
    { toFun := fun j => (q j).val
      inj' := fun _ _ heq => q.injective (Subtype.ext heq) }
  refine ⟨Fintype.card I, e, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  · intro j
    exact (q j).property
  · intro y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := (D.cover (Fin.append p y)).mp hy
      have hcell : IsAnalyticCell {z : Space n | Fin.append p z ∈ D.cell i} := by
        rcases (D.analyticCell i).fixedParameters p with hempty | hcell
        · have hz : y ∈ {z : Space n | Fin.append p z ∈ D.cell i} := hi
          rw [hempty] at hz
          exact False.elim hz
        · exact hcell
      refine ⟨q.symm ⟨i, hcell⟩, ?_⟩
      change Fin.append p y ∈ D.cell ((q (q.symm ⟨i, hcell⟩)).val)
      rw [q.apply_symm_apply]
      exact hi
    · rintro ⟨j, hj⟩
      exact (D.cover (Fin.append p y)).mpr ⟨e j, hj⟩
  · intro i j hij
    refine disjoint_left.mpr ?_
    intro y hyi hyj
    change Fin.append p y ∈ D.cell (e i) at hyi
    change Fin.append p y ∈ D.cell (e j) at hyj
    exact (D.disjoint (e i) (e j) (fun heq => hij (e.injective heq))).notMem_of_mem_left
      hyi hyj

end Hilbert16.Preparation
