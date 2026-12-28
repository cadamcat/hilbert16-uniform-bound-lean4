import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Uniform bounds for finite nonvanishing holomorphic families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

theorem complexify_continuous (n : ℕ) : Continuous (@complexify n) := by
  exact continuous_pi (fun k => Complex.continuous_ofReal.comp (continuous_apply k))

theorem complex_argumentCube_isCompact (n : ℕ) :
    IsCompact (complexify '' argumentCube n) :=
  (argumentCube_isCompact n).image (complexify_continuous n)

/-- A finite nonvanishing holomorphic family and its reciprocals are
uniformly bounded on one open neighborhood of a compact set.
Source: 09-subdivision.tex:69–76. -/
theorem finite_complex_units_bounded {n N : ℕ} {S W : Set (ComplexSpace n)}
    (hS : IsCompact S) (hSW : S ⊆ W) (hW : IsOpen W)
    (U : Fin N → ComplexSpace n → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (U i) W)
    (hn : ∀ i z, z ∈ W → U i z ≠ 0) :
    ∃ V : Set (ComplexSpace n), IsOpen V ∧ S ⊆ V ∧ V ⊆ W ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ i z, z ∈ V → ‖U i z‖ ≤ K ∧ ‖(U i z)⁻¹‖ ≤ K := by
  let T (z : ComplexSpace n) : ComplexSpace (N + N) :=
    Fin.append (fun i => U i z) (fun i => (U i z)⁻¹)
  have hc (z : ComplexSpace n) (hz : z ∈ S) : ContinuousAt T z := by
    have ht : AnalyticAt ℂ T z := by
      apply AnalyticAt.pi
      intro k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [T, Fin.append_left]
        exact ha i z (hSW hz)
      · simp only [T, Fin.append_right]
        exact (ha i z (hSW hz)).inv (hn i z (hSW hz))
    exact ht.continuousAt
  obtain ⟨O, hSO, hO, hb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hS hc
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  let K : ℝ := max 1 B
  refine ⟨O ∩ W, hO.inter hW, fun z hz => ⟨hSO hz, hSW hz⟩,
    inter_subset_right, K, le_max_left _ _, fun i z hz => ?_⟩
  have ht : ‖T z‖ ≤ K := (hB (T z) ⟨z, hz.1, rfl⟩).trans (le_max_right _ _)
  constructor
  · exact (show ‖U i z‖ ≤ ‖T z‖ by
      simpa only [T, Fin.append_left] using norm_le_pi_norm (T z) (Fin.castAdd N i)).trans ht
  · exact (show ‖(U i z)⁻¹‖ ≤ ‖T z‖ by
      simpa only [T, Fin.append_right] using norm_le_pi_norm (T z) (Fin.natAdd N i)).trans ht

#print axioms complex_argumentCube_isCompact
#print axioms finite_complex_units_bounded

end Hilbert16.ScalarSubdivision
