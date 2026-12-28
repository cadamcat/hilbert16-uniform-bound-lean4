import Hilbert16.Preparation.CellTopology
import Hilbert16.Preparation.Statements
/-!
# Empty interior of frontiers of finite locally closed unions

A locally closed set is an intersection of an open set and a closed set.
Its frontier lies in the union of their closed frontiers, which has empty interior.
The same empty-interior conclusion holds for frontiers of finite unions
of locally closed sets.
-/

namespace Hilbert16.Preparation

open Set

/-- The frontier of a locally closed coordinate-space set has empty interior. -/
theorem IsLocallyClosed.interior_frontier {n : ℕ} {S : Set (Space n)}
    (hS : IsLocallyClosed S) : interior (frontier S) = ∅ := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  have hfrontU : interior (frontier U) = ∅ := by
    have h := _root_.interior_frontier hU.isClosed_compl
    simpa only [frontier_compl] using h
  have hfrontZ : interior (frontier Z) = ∅ := _root_.interior_frontier hZ
  have hfrontUnion : interior (frontier U ∪ frontier Z) = ∅ :=
    (interior_union_isClosed_of_interior_empty isClosed_frontier hfrontZ).trans hfrontU
  have hsub : frontier (U ∩ Z) ⊆ frontier U ∪ frontier Z :=
    (frontier_inter_subset U Z).trans
      (union_subset_union inter_subset_left inter_subset_right)
  exact eq_empty_of_subset_empty ((interior_mono hsub).trans_eq hfrontUnion)

/-- The frontier of a finite union of locally closed sets has empty interior. -/
theorem interior_frontier_iUnion_locallyClosed {n c : ℕ}
    (C : Fin c → Set (Space n)) (hC : ∀ i, IsLocallyClosed (C i)) :
    interior (frontier (⋃ i, C i)) = ∅ := by
  classical
  have hfinite (J : Finset (Fin c)) :
      interior (⋃ i ∈ J, frontier (C i)) = ∅ := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J _hi ih =>
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact (interior_union_isClosed_of_interior_empty isClosed_frontier ih).trans
          (IsLocallyClosed.interior_frontier (hC i))
  have hfront : interior (⋃ i, frontier (C i)) = ∅ := by
    simpa using hfinite Finset.univ
  have hsub : frontier (⋃ i, C i) ⊆ ⋃ i, frontier (C i) := by
    simpa using (Finset.univ : Finset (Fin c)).frontier_biUnion_subset C
  exact eq_empty_of_subset_empty ((interior_mono hsub).trans_eq hfront)

end Hilbert16.Preparation
