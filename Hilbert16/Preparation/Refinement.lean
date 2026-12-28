import Mathlib.Data.Fintype.EquivFin
import Hilbert16.Preparation.CellIsolation
import Hilbert16.Preparation.Definability
import Hilbert16.Preparation.Statements
/-!
# Consequences of analytic cell refinement

Compatibility with one definable set lets us select a finite partition of
that set from a partition of the whole space. Applied to a restricted analytic
zero set, this gives finiteness of its ambient isolated zeros.
-/

namespace Hilbert16.Preparation

open Set

/-- Analytic cell refinement supplies a finite partition of every definable set. -/
theorem AnalyticCellRefinement.exists_partition
    (h : AnalyticCellRefinement) {n : ℕ} {S : Set (Space n)}
    (hS : GloballySubanalytic S) : Nonempty (AnalyticCellPartition S) := by
  classical
  obtain ⟨D, hcompat, _⟩ := h n 1 0 (fun _ => S) (fun i => Fin.elim0 i)
    (fun _ => hS) (fun i => Fin.elim0 i)
  let I := {i : Fin D.count // D.cell i ⊆ S}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨{
    count := Fintype.card I
    cell := fun i => D.cell (e i).val
    analyticCell := fun i => D.analyticCell (e i).val
    definableCell := fun i => D.definableCell (e i).val
    cover := ?_
    disjoint := ?_
    cylindrical := ?_
  }⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (D.cover x).mp (mem_univ x)
      have hiS : D.cell i ⊆ S := by
        rcases hcompat i 0 with hiS | hdisjoint
        · exact hiS
        · exact False.elim (hdisjoint.notMem_of_mem_left hi hx)
      refine ⟨e.symm ⟨i, hiS⟩, ?_⟩
      simpa only [e.apply_symm_apply] using hi
    · rintro ⟨i, hi⟩
      exact (e i).property hi
  · intro i j hne
    apply D.disjoint
    intro he
    exact hne (e.injective (Subtype.ext he))
  · intro m hm i j
    exact D.cylindrical m hm (e i).val (e j).val

/-- Analytic refinement implies finiteness of ambient isolated zeros in the closed argument cube. -/
theorem AnalyticCellRefinement.finite_restrictedIsolatedZeros
    (h : AnalyticCellRefinement) {n m : ℕ} (F : Space n → Space m)
    (hF : AnalyticOnNhd ℝ F (argumentCube n)) :
    {x | x ∈ argumentCube n ∧ IsIsolatedZeroWithin F univ x}.Finite := by
  obtain ⟨D⟩ := h.exists_partition (globallySubanalytic_restrictedZeroSet F hF)
  apply (D.finite_isolatedZeros (fun _ hx => hx.2)).subset
  intro x hx
  exact ⟨⟨hx.1, hx.2.2.1⟩, hx.2⟩

end Hilbert16.Preparation
