import Hilbert16.Preparation.CellTopology
import Hilbert16.Preparation.FiberCellFamilies
import Hilbert16.Preparation.FrontierTopology
import Hilbert16.Preparation.Refinement
import Hilbert16.Preparation.Statements
/-!
# Empty interior of planar fiber-frontier unions

Analytic cell refinement expresses each definable fiber as a finite union
of locally closed cells. Its frontier has empty interior, and a finite
union of these closed frontiers also has empty interior.
-/

namespace Hilbert16.Preparation

open Set

/-- Analytic refinement excludes interior points in finite unions of actual fiber frontiers. -/
theorem AnalyticCellRefinement.interior_planeFiberFrontiers
    (h : AnalyticCellRefinement) {k M : ℕ}
    (S : Fin M → Set (Space (k + 2)))
    (hS : ∀ i, GloballySubanalytic (S i)) (p : Space k) :
    interior {z : Space 2 | ∃ i, z ∈ frontier (planeFiber (S i) p)} = ∅ := by
  classical
  have hfront (i : Fin M) : interior (frontier (planeFiber (S i) p)) = ∅ := by
    obtain ⟨D⟩ := AnalyticCellRefinement.exists_partition h (hS i)
    obtain ⟨c, e, _hc, hcell, hcover, _hdisjoint⟩ := D.exists_fixedParameters_cells p
    let C : Fin c → Set (Space 2) :=
      fun j => {z | Fin.append p z ∈ D.cell (e j)}
    have heq : planeFiber (S i) p = ⋃ j, C j := by
      ext z
      change (Fin.append p z ∈ S i) ↔ z ∈ ⋃ j, C j
      rw [mem_iUnion]
      exact hcover z
    rw [heq]
    exact interior_frontier_iUnion_locallyClosed C (fun j => (hcell j).isLocallyClosed)
  have hfinite (J : Finset (Fin M)) :
      interior (⋃ i ∈ J, frontier (planeFiber (S i) p)) = ∅ := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J _hi ih =>
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact (interior_union_isClosed_of_interior_empty isClosed_frontier ih).trans
          (hfront i)
  have heq : {z : Space 2 | ∃ i, z ∈ frontier (planeFiber (S i) p)} =
      ⋃ i, frontier (planeFiber (S i) p) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [heq]
  simpa using hfinite Finset.univ

end Hilbert16.Preparation
