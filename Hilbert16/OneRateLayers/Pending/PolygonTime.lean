import Hilbert16.OneRateLayers.PassageSetup
/-!
# The layer polygon stays near the real slow interval
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma norm_log_le (q : ℂ) (hq : 1 ≤ ‖q‖) : ‖Complex.log q‖ ≤ Real.log ‖q‖ + 4 := by
  have hlog : Complex.log q = (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := rfl
  rw [hlog]
  have h1 : ‖(Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I‖ ≤
      ‖(Real.log ‖q‖ : ℂ)‖ + ‖(Complex.arg q : ℂ) * Complex.I‖ := norm_add_le _ _
  have h2 : ‖(Complex.arg q : ℂ) * Complex.I‖ = |Complex.arg q| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h3 : ‖(Real.log ‖q‖ : ℂ)‖ = Real.log ‖q‖ :=
    Complex.norm_of_nonneg (Real.log_nonneg hq)
  have h4 : |Complex.arg q| ≤ 4 := by
    have hp1 := Complex.neg_pi_lt_arg q
    have hp2 := Complex.arg_le_pi q
    have hp3 := Real.pi_le_four
    rw [abs_le]
    constructor <;> linarith
  linarith

private lemma log_le_two_mul_sqrt (r : ℝ) (hr : 0 < r) : Real.log r ≤ 2 * Real.sqrt r := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h1 : Real.log (Real.sqrt r) ≤ Real.sqrt r - 1 := Real.log_le_sub_one_of_pos hsr
  have h2 : Real.log (Real.sqrt r) = Real.log r / 2 := Real.log_sqrt hr.le
  linarith

private lemma norm_log_div_norm_lt {ε : ℝ} (hε : 0 < ε) {T : ℝ}
    (hT : 5 ≤ T) (hT1 : (4 / ε) ^ 2 + 1 ≤ T) (hT2 : 8 / ε + 1 ≤ T)
    {q : ℂ} (hq : q ∈ clockSector T 3) :
    ‖Complex.log q‖ / ‖q‖ < ε := by
  have hqT : T < q.re := hq.1
  have hqre : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hrT : T < ‖q‖ := lt_of_lt_of_le hqT hqre
  set r := ‖q‖
  have hr5 : 5 < r := lt_of_le_of_lt hT hrT
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hlog_le : ‖Complex.log q‖ ≤ Real.log r + 4 := norm_log_le q hr1
  have hlog_sqrt : Real.log r ≤ 2 * Real.sqrt r := log_le_two_mul_sqrt r hr0
  have h1 : ‖Complex.log q‖ ≤ 2 * Real.sqrt r + 4 := by linarith
  have h2 : 4 < (ε / 2) * r := by
    have : 8 / ε + 1 < r := lt_of_le_of_lt hT2 hrT
    have : 8 / ε < r := by linarith
    have : 8 < r * ε := (div_lt_iff₀ hε).1 this
    linarith
  have h3 : 2 * Real.sqrt r < (ε / 2) * r := by
    have : (4 / ε) ^ 2 + 1 < r := lt_of_le_of_lt hT1 hrT
    have hsq : (4 / ε) ^ 2 < r := by linarith
    have hpos : 0 ≤ 4 / ε := by positivity
    have hsqrt : 4 / ε < Real.sqrt r := (Real.lt_sqrt hpos).2 hsq
    have hprod : 0 < (ε / 2) * Real.sqrt r * (Real.sqrt r - 4 / ε) := by positivity
    have heq : (ε / 2) * Real.sqrt r * (Real.sqrt r - 4 / ε) =
        (ε / 2) * (Real.sqrt r ^ 2) - 2 * Real.sqrt r := by
      calc (ε / 2) * Real.sqrt r * (Real.sqrt r - 4 / ε)
        _ = (ε / 2) * Real.sqrt r * Real.sqrt r - (ε / 2) * Real.sqrt r * (4 / ε) := mul_sub _ _ _
        _ = (ε / 2) * (Real.sqrt r ^ 2) - 2 * Real.sqrt r := by
          have hεne : ε ≠ 0 := ne_of_gt hε
          congr 1
          · ring
          · calc (ε / 2) * Real.sqrt r * (4 / ε)
              _ = (ε * (4 / ε) / 2) * Real.sqrt r := by ring
              _ = (4 / 2) * Real.sqrt r := by rw [mul_div_cancel₀ 4 hεne]
              _ = 2 * Real.sqrt r := by ring
    rw [heq, Real.sq_sqrt hr0.le] at hprod
    linarith
  have hbound : ‖Complex.log q‖ < ε * r := by linarith
  exact (div_lt_iff₀ hr0).2 hbound

/- Proof sketch. For `q` in the sector, `0 < re q`, so `|arg q| < π/2` and `‖log q‖ ≤ log ‖q‖ + π/2`; also `‖q‖ ≥ re q > T`. Segment 0: `D/q = σ log q / q`, take `t = 0`. Segment 1: `D/q = σ + (1 - 2σ) log q / q`, take `t = σ`. Segment 2: `D/q = 1 - (1 - σ) log q / q`, take `t = 1`. In each case the distance is at most `‖log q‖ / ‖q‖ ≤ (log r + 2) / r` with `r = ‖q‖`; choose `T ≥ 5` with `(log r + 2) / r < ε` for `r ≥ T` (`Real.tendsto_log_div_self` or `Real.log_le_sub_one_of_pos` with `log r ≤ 2 √r`). -/
/-- For large clocks in the logarithmic sector, every point of the layer polygon divided by `q` lies within `ε` of the real slow interval. -/
theorem exists_polygonThreshold {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 5 ≤ T ∧ ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < ε := by
  set T := max 5 (max ((4 / ε) ^ 2 + 1) (8 / ε + 1))
  have hT : 5 ≤ T := le_max_left 5 _
  have hT1 : (4 / ε) ^ 2 + 1 ≤ T := le_trans (le_max_left _ _) (le_max_right 5 _)
  have hT2 : 8 / ε + 1 ≤ T := le_trans (le_max_right _ _) (le_max_right 5 _)
  refine ⟨T, hT, fun q hq j σ hσ => ?_⟩
  have hbound : ‖Complex.log q‖ / ‖q‖ < ε := norm_log_div_norm_lt hε hT hT1 hT2 hq
  have hqT : T < q.re := hq.1
  have hr5 : 5 < q.re := lt_of_le_of_lt hT hqT
  have hq0 : q ≠ 0 := by
    intro h
    have : q.re = 0 := by rw [h, Complex.zero_re]
    linarith
  fin_cases j
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hid : polygonPoint q 0 σ - (0 : ℂ) * q = ((σ : ℝ) : ℂ) * Complex.log q := by
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset]
    have hdiv : polygonPoint q 0 σ / q - (0 : ℂ) = (((σ : ℝ) : ℂ) * Complex.log q) / q := by
      rw [← hid, zero_mul, sub_zero, sub_zero]
    calc ‖polygonPoint q 0 σ / q - (0 : ℂ)‖
      _ = ‖(((σ : ℝ) : ℂ) * Complex.log q) / q‖ := by rw [hdiv]
      _ = ‖((σ : ℝ) : ℂ) * (Complex.log q / q)‖ := by rw [mul_div_assoc]
      _ = ‖((σ : ℝ) : ℂ)‖ * ‖Complex.log q / q‖ := norm_mul _ _
      _ = |σ| * (‖Complex.log q‖ / ‖q‖) := by rw [Complex.norm_real, Real.norm_eq_abs, norm_div]
      _ ≤ 1 * (‖Complex.log q‖ / ‖q‖) := by
        have : |σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
        have : 0 ≤ ‖Complex.log q‖ / ‖q‖ := by positivity
        nlinarith
      _ = ‖Complex.log q‖ / ‖q‖ := one_mul _
      _ < ε := hbound
  · refine ⟨σ, hσ, ?_⟩
    have hid : polygonPoint q 1 σ - (σ : ℂ) * q = ((1 - 2 * σ : ℝ) : ℂ) * Complex.log q := by
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset]
      ring
    have hdiv : polygonPoint q 1 σ / q - (σ : ℂ) = (((1 - 2 * σ : ℝ) : ℂ) * Complex.log q) / q := by
      rw [← hid, sub_div, mul_div_cancel_right₀ _ hq0]
    calc ‖polygonPoint q 1 σ / q - (σ : ℂ)‖
      _ = ‖(((1 - 2 * σ : ℝ) : ℂ) * Complex.log q) / q‖ := by rw [hdiv]
      _ = ‖((1 - 2 * σ : ℝ) : ℂ) * (Complex.log q / q)‖ := by rw [mul_div_assoc]
      _ = ‖((1 - 2 * σ : ℝ) : ℂ)‖ * ‖Complex.log q / q‖ := norm_mul _ _
      _ = |1 - 2 * σ| * (‖Complex.log q‖ / ‖q‖) := by rw [Complex.norm_real, Real.norm_eq_abs, norm_div]
      _ ≤ 1 * (‖Complex.log q‖ / ‖q‖) := by
        have : |1 - 2 * σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
        have : 0 ≤ ‖Complex.log q‖ / ‖q‖ := by positivity
        nlinarith
      _ = ‖Complex.log q‖ / ‖q‖ := one_mul _
      _ < ε := hbound
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hid : polygonPoint q 2 σ - (1 : ℂ) * q = ((-(1 - σ) : ℝ) : ℂ) * Complex.log q := by
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset]
      ring
    have hdiv : polygonPoint q 2 σ / q - (1 : ℂ) = (((-(1 - σ) : ℝ) : ℂ) * Complex.log q) / q := by
      rw [← hid, sub_div, one_mul, div_self hq0]
    calc ‖polygonPoint q 2 σ / q - (1 : ℂ)‖
      _ = ‖(((-(1 - σ) : ℝ) : ℂ) * Complex.log q) / q‖ := by rw [hdiv]
      _ = ‖((-(1 - σ) : ℝ) : ℂ) * (Complex.log q / q)‖ := by rw [mul_div_assoc]
      _ = ‖((-(1 - σ) : ℝ) : ℂ)‖ * ‖Complex.log q / q‖ := norm_mul _ _
      _ = |-(1 - σ)| * (‖Complex.log q‖ / ‖q‖) := by rw [Complex.norm_real, Real.norm_eq_abs, norm_div]
      _ ≤ 1 * (‖Complex.log q‖ / ‖q‖) := by
        have : |-(1 - σ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
        have : 0 ≤ ‖Complex.log q‖ / ‖q‖ := by positivity
        nlinarith
      _ = ‖Complex.log q‖ / ‖q‖ := one_mul _
      _ < ε := hbound

end Hilbert16.OneRateLayers
