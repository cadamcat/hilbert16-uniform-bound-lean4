import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Real parts along the layer polygon
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `(polygonOffset q).re = Real.log ‖q‖` (`Complex.log_re`), which is `≥ 0` since `‖q‖ ≥ q.re > 5`; and `3 * Real.log ‖q‖ < q.re` from the sector, so `q.re - 2 * Real.log ‖q‖ ≥ 0`. `Fin.cases` on `j` (`fin_cases j`), `simp [polygonPoint, polygonStart, polygonVelocity]`, real parts `0 + σ ℓ`, `ℓ + σ (q.re - 2ℓ)`, `q.re - ℓ + σ ℓ` with `ℓ = Real.log ‖q‖`, `σ ∈ [0,1]`; `nlinarith`. -/
/-- Along the layer polygon the real part of the fast time stays between zero and the real part of the clock. -/
theorem polygonPoint_re_mem {T : ℝ} (hT : 5 ≤ T) {q : ℂ} (hq : q ∈ clockSector T 3) (j : Fin 3)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (polygonPoint q j σ).re ∧ (polygonPoint q j σ).re ≤ q.re := by
  have hre : T < q.re := hq.1
  have hq1 : 1 < ‖q‖ := by
    have hqre : 5 < q.re := lt_of_le_of_lt hT hre
    linarith [Complex.re_le_norm q]
  have hlog : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq1.le
  have hlog3 : 3 * Real.log ‖q‖ < q.re := by
    simpa using hq.2
  have hlogre : (polygonOffset q).re = Real.log ‖q‖ := by
    simp [polygonOffset, Complex.log_re]
  have hσ0 : 0 ≤ σ := hσ.1
  have hσ1 : σ ≤ 1 := hσ.2
  fin_cases j <;>
    simp [polygonPoint, polygonStart, polygonVelocity, hlogre,
      Complex.add_re, Complex.sub_re, Complex.mul_re] <;>
    constructor <;> nlinarith [mul_nonneg hσ0 hlog,
      mul_le_mul_of_nonneg_right hσ1 hlog]

end Hilbert16.OneRateLayers
