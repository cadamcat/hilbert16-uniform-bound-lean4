import Hilbert16.ScalarSubdivision.OuterTaylorFields
/-! # Exact constant factors of translated Taylor fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def constantTaylorCorrection (c : ℕ → ℝ) (m : ℕ) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range m, (c (k + 1) / c 0 : ℝ) * z ^ (k + 1)) +
    (c m / c 0 : ℝ) * z ^ (m + 1) * H z

/-- Factoring the actual constant coefficient retains every positive
degree term and the full analytic remainder. Source: 09-subdivision.tex:454–465. -/
theorem constant_taylor_field_identity (c : ℕ → ℝ) (m : ℕ) (H F : ℂ → ℂ)
    (hc : c 0 ≠ 0)
    (hF : ∀ z, F z = (∑ k ∈ Finset.range (m + 1), (c k : ℂ) * z ^ k) +
      (c m : ℂ) * z ^ (m + 1) * H z) (z : ℂ) :
    F z = (c 0 : ℂ) * (1 + constantTaylorCorrection c m H z) := by
  have hcc : (c 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hterm (k : ℕ) : (c 0 : ℂ) * ((c k / c 0 : ℝ) * z ^ k) = (c k : ℂ) * z ^ k := by
    push_cast
    field_simp
  have hrem : (c 0 : ℂ) * ((c m / c 0 : ℝ) * z ^ (m + 1) * H z) =
      (c m : ℂ) * z ^ (m + 1) * H z := by
    push_cast
    field_simp
  rw [hF z, Finset.sum_range_succ']
  simp only [constantTaylorCorrection, mul_add, mul_one, Finset.mul_sum, hterm, hrem,
    pow_zero, mul_one]
  ring

theorem constantTaylorCorrection_analyticAt (c : ℕ → ℝ) (m : ℕ) {H : ℂ → ℂ}
    {z : ℂ} (hH : AnalyticAt ℂ H z) : AnalyticAt ℂ (constantTaylorCorrection c m H) z := by
  exact (Finset.analyticAt_fun_sum _ (fun k _ => analyticAt_const.mul (analyticAt_id.pow _))).add
    ((analyticAt_const.mul (analyticAt_id.pow _)).mul hH)

#print axioms constant_taylor_field_identity
#print axioms constantTaylorCorrection_analyticAt

end Hilbert16.ScalarSubdivision
