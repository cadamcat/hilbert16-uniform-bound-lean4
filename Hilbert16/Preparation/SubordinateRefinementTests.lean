import Hilbert16.Preparation.CompatibleCoverPartitions
import Hilbert16.Preparation.Statements
/-!
# Analytic refinement subordinate to a finite cover

Compatible refinement with a definable set and its finite cover gives
a selected analytic partition whose cells retain their parent cover
members, analyticity of test functions, and constant test signs.
-/

namespace Hilbert16.Preparation

open Set

/-- Analytic refinement can retain finite-cover subordination and all test signs. -/
theorem AnalyticCellRefinement.exists_subordinate_partition_with_signs
    (h : AnalyticCellRefinement) {n c N : ℕ} {S : Set (Space n)}
    (hS : GloballySubanalytic S) (A : Fin c → Set (Space n))
    (hA : ∀ i, GloballySubanalytic (A i))
    (hcover : ∀ x, x ∈ S ↔ ∃ i, x ∈ A i)
    (f : Fin N → Space n → ℝ)
    (hf : ∀ i, GloballySubanalyticOn univ (f i)) :
    ∃ (D : AnalyticCellPartition S) (parent : Fin D.count → Fin c),
      (∀ i, D.cell i ⊆ A (parent i)) ∧
      ∀ i j, AnalyticOn ℝ (f j) (D.cell i) ∧
        HasConstantSign (f j) (D.cell i) := by
  obtain ⟨D, hcompat, htests⟩ :=
    h n (c + 1) N (Fin.cases S A) f (Fin.cases hS hA) hf
  obtain ⟨E, e, parent, _hcount, hcell, hsub⟩ :=
    D.exists_subordinate_partition_of_compatible_cover A (subset_univ S)
      (fun i => hcompat i 0) hcover (fun i j => hcompat i j.succ)
  refine ⟨E, parent, hsub, ?_⟩
  intro i j
  simpa only [hcell i] using htests (e i) j

end Hilbert16.Preparation
