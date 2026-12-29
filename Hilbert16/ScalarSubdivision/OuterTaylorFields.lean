import Hilbert16.ScalarSubdivision.InnerTaylorIdentity
/-! # Exact monomial factors outside the coefficient balance scale -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def outerTaylorCorrection {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ j, (lower j / leading : ℝ) / z ^ (m - j.val)) + z * H z

/-- Factoring the highest retained monomial keeps every lower term and
the full Taylor remainder. Source: 09-subdivision.tex:470–477. -/
theorem outer_taylor_field_identity {m : ℕ} (c : ℕ → ℝ) (H F : ℂ → ℂ)
    (hleading : c m ≠ 0)
    (hF : ∀ z, F z = (∑ k ∈ Finset.range (m + 1), (c k : ℂ) * z ^ k) +
      (c m : ℂ) * z ^ (m + 1) * H z) {z : ℂ} (hz : z ≠ 0) :
    F z = (c m : ℂ) * z ^ m *
      (1 + outerTaylorCorrection (c m) (fun j : Fin m => c j.val) H z) := by
  have hlc : (c m : ℂ) ≠ 0 := by exact_mod_cast hleading
  have hterm (j : Fin m) :
      (c m : ℂ) * z ^ m * ((c j.val / c m : ℝ) / z ^ (m - j.val)) =
        (c j.val : ℂ) * z ^ j.val := by
    have hpow : z ^ m = z ^ (m - j.val) * z ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt j.isLt)]
    rw [hpow]
    push_cast
    field_simp
  rw [hF z, Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range (fun k => (c k : ℂ) * z ^ k)]
  simp only [outerTaylorCorrection, mul_add, Finset.mul_sum, hterm, pow_succ]
  ring

theorem outerTaylorCorrection_analyticAt {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {H : ℂ → ℂ} {z : ℂ} (hH : AnalyticAt ℂ H z) (hz : z ≠ 0) :
    AnalyticAt ℂ (outerTaylorCorrection leading lower H) z := by
  apply (Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add
    (analyticAt_id.mul hH)
  exact analyticAt_const.div (analyticAt_id.pow _) (pow_ne_zero _ hz)

end Hilbert16.ScalarSubdivision
