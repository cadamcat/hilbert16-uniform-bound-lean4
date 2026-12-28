import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
/-! # Logarithmic jet bounds from shrinking complex balls -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint

/-- Cauchy estimates on exponentially shrinking balls give logarithmic jet growth linear in
the size parameter and the logarithm of the scale bound.
Use a Cauchy step `δ = r / (N + 1)` at the center for
`r = ε * exp (-c * s) / (C₀ * W) ^ q`. The jet norm is bounded by
`max 1 M * exp (c * s) * ((N + 1) / r) ^ N`, since `r ≤ 1` and `word.length ≤ N`.
Take logarithms. All constant terms are absorbed into `A`, and take `B` at least both
`(N + 1) * c` and `N * q`.
Source: `04-calculus.tex:90–158,245–313`. -/
theorem exists_exponentialRadius_logJetBound {d : ℕ} (q N : ℕ) (C₀ ε M c : ℝ)
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (W s : ℝ), 1 ≤ W → 0 ≤ s →
      ∀ (f : ComplexSpace d → ℂ) (x₀ : ComplexSpace d)
        (w : List (ComplexDerivativeSlot d)), w.length ≤ N →
        AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C₀ * W) ^ q)) →
        (∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C₀ * W) ^ q),
          ‖f x‖ ≤ M * Real.exp (c * s)) →
        logPlusNorm (complexIndependentJet w f x₀) ≤ A + B * s + B * Real.log W := by
  refine ⟨Real.log (max 1 M) + (N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε
      + (N : ℝ) * (q : ℝ) * Real.log C₀,
    ((N : ℝ) + 1) * c + (N : ℝ) * (q : ℝ), ?_, ?_, ?_⟩
  · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h1 : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h3 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε₁
    have h4 : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have h5 : 0 ≤ (N : ℝ) * Real.log ((N : ℝ) + 1) := mul_nonneg hN h2
    have h6 : (N : ℝ) * Real.log ε ≤ 0 := by nlinarith
    have h7 : 0 ≤ (N : ℝ) * (q : ℝ) * Real.log C₀ := mul_nonneg (mul_nonneg hN hq) h4
    linarith
  · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact add_nonneg (mul_nonneg (by linarith) hc) (mul_nonneg hN hq)
  · intro W s hW hs f x₀ w hw hf hbnd
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hC : 0 < C₀ := by linarith
    have hW0 : 0 < W := by linarith
    have hs' : 0 ≤ c * s := mul_nonneg hc hs
    have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀ hW
    have hPpos : 0 < (C₀ * W) ^ q := pow_pos (mul_pos hC hW0) q
    have hP1 : 1 ≤ (C₀ * W) ^ q := one_le_pow₀ hCW
    have hexp_le : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-(c * s)) := Real.exp_pos _
    set r := ε * Real.exp (-(c * s)) / (C₀ * W) ^ q with hr_def
    have hr_pos : 0 < r := div_pos (mul_pos hε hexp_pos) hPpos
    have hr_le : r ≤ 1 := by
      rw [hr_def, div_le_one hPpos]
      have := mul_le_mul hε₁ hexp_le hexp_pos.le zero_le_one
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNne : (N : ℝ) + 1 ≠ 0 := hNpos.ne'
    set δ := r / ((N : ℝ) + 1) with hδ_def
    have hδ_pos : 0 < δ := div_pos hr_pos hNpos
    have hδ_mul : ((N : ℝ) + 1) * δ = r := by
      rw [hδ_def]
      field_simp
    have hlenR : (w.length : ℝ) ≤ N := by exact_mod_cast hw
    have hmem_pos : 0 < r - (w.length : ℝ) * δ := by
      have h := mul_le_mul_of_nonneg_right hlenR hδ_pos.le
      nlinarith
    have hmem : x₀ ∈ Metric.ball x₀ (r - (w.length : ℝ) * δ) := by
      rw [Metric.mem_ball, dist_self]
      exact hmem_pos
    have hcj := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
      (R := r) (M := M * Real.exp (c * s)) hf hbnd w hδ_pos hmem
    set T : ℝ := ((N : ℝ) + 1) / r with hT_def
    have hT1 : 1 ≤ T := by
      rw [hT_def, one_le_div hr_pos]
      linarith
    have hT0 : 0 ≤ T := by linarith
    have hT_pos : 0 < T := by linarith
    have hδT : δ = T⁻¹ := by
      rw [hδ_def, hT_def, inv_div]
    have hmax_nonneg : 0 ≤ max 1 M * Real.exp (c * s) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_pos _).le
    have hjet_bd : ‖complexIndependentJet w f x₀‖ ≤ max 1 M * Real.exp (c * s) * T ^ N := by
      have e1 : M * Real.exp (c * s) / δ ^ w.length = M * Real.exp (c * s) * T ^ w.length := by
        rw [hδT, inv_pow, div_inv_eq_mul]
      have e2 : T ^ w.length ≤ T ^ N := pow_le_pow_right₀ hT1 hw
      have e3 : M * Real.exp (c * s) * T ^ w.length ≤ max 1 M * Real.exp (c * s) * T ^ N :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) e2
          (pow_nonneg hT0 _) hmax_nonneg
      linarith
    have hK1 : 1 ≤ max 1 M * Real.exp (c * s) * T ^ N := by
      have h1 : 1 ≤ max 1 M := le_max_left _ _
      have h2 : 1 ≤ Real.exp (c * s) := Real.one_le_exp hs'
      have h3 : 1 ≤ T ^ N := one_le_pow₀ hT1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hlog_le : logPlusNorm (complexIndependentJet w f x₀) ≤
        Real.log (max 1 M * Real.exp (c * s) * T ^ N) := by
      unfold logPlusNorm
      apply Real.log_le_log
      · exact lt_of_lt_of_le one_pos (le_max_left _ _)
      · exact max_le hK1 hjet_bd
    have hmax_pos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hlogK : Real.log (max 1 M * Real.exp (c * s) * T ^ N)
        = Real.log (max 1 M) + c * s + (N : ℝ) * Real.log T := by
      rw [Real.log_mul (mul_pos hmax_pos (Real.exp_pos _)).ne' (pow_pos hT_pos N).ne',
        Real.log_mul hmax_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    have hlogT : Real.log T = Real.log ((N : ℝ) + 1) - Real.log r := by
      rw [hT_def, Real.log_div hNne hr_pos.ne']
    have hlogr : Real.log r = Real.log ε - c * s - (q : ℝ) * (Real.log C₀ + Real.log W) := by
      rw [hr_def, Real.log_div (mul_pos hε hexp_pos).ne' hPpos.ne',
        Real.log_mul hε.ne' hexp_pos.ne', Real.log_exp, Real.log_pow,
        Real.log_mul hC.ne' hW0.ne']
      ring
    have hlogW : 0 ≤ Real.log W := Real.log_nonneg hW
    refine le_trans hlog_le ?_
    rw [hlogK, hlogT, hlogr]
    nlinarith [mul_nonneg (mul_nonneg hN hq) hs,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1) hc) hlogW]

end Hilbert16.MixedLayers
