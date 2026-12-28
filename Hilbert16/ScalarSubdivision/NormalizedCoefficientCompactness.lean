import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
/-! # Compact normalized coefficient and inverse-pole parameter sets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

def normalizedCoefficientSet (M : ℕ) : Set (Fin (M + 1) → ℝ) :=
  {c | ∑ k, |c k| = 1}

theorem normalizedCoefficientSet_coeff_le {M : ℕ} {c : Fin (M + 1) → ℝ}
    (hc : c ∈ normalizedCoefficientSet M) (k : Fin (M + 1)) : |c k| ≤ 1 := by
  have h : |c k| ≤ ∑ l, |c l| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (c l)) (Finset.mem_univ k)
  exact h.trans_eq hc

theorem normalizedCoefficientSet_isCompact (M : ℕ) : IsCompact (normalizedCoefficientSet M) := by
  have hf : Continuous (fun c : Fin (M + 1) → ℝ => ∑ k, |c k|) :=
    continuous_finset_sum _ (fun k _ => (continuous_apply k).abs)
  have hclosed : IsClosed (normalizedCoefficientSet M) := isClosed_eq hf continuous_const
  have hsub : normalizedCoefficientSet M ⊆ Metric.closedBall (0 : Fin (M + 1) → ℝ) 1 := by
    intro c hc
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    simpa only [Real.norm_eq_abs] using normalizedCoefficientSet_coeff_le hc k
  exact (isCompact_closedBall (0 : Fin (M + 1) → ℝ) 1).of_isClosed_subset hclosed hsub

theorem normalizedRationalNumerator_coefficients_mem {M : ℕ} (N D : Polynomial ℝ)
    (hdegree : N.natDegree ≤ M) (hN : N ≠ 0) (hD : D.eval 0 ≠ 0) :
    (fun k : Fin (M + 1) => (normalizedRationalNumerator M N D).coeff k.val) ∈
      normalizedCoefficientSet M :=
  normalizedRationalNumerator_scale N D hdegree hN hD

/-- Numerator coefficients, bounded inverse pole locations and the closed
smaller real state interval lie in a fixed compact parameter set.
Source: 09-subdivision.tex:326–340. -/
theorem normalizedRationalParameters_isCompact (M q : ℕ) (B δ : ℝ) :
    IsCompact ((normalizedCoefficientSet M ×ˢ Metric.closedBall (0 : Fin q → ℂ) B) ×ˢ Icc (-δ) δ) :=
  ((normalizedCoefficientSet_isCompact M).prod (isCompact_closedBall _ B)).prod isCompact_Icc

#print axioms normalizedCoefficientSet_isCompact
#print axioms normalizedRationalParameters_isCompact

end Hilbert16.ScalarSubdivision
