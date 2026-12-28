import Mathlib.Analysis.Complex.CauchyIntegral
/-! # Cauchy bounds for the coefficients of a convergent power series -/

noncomputable section

namespace Hilbert16.AdditiveA

open scoped Real

/- Proof sketch. On the ball of radius `r` the function `D` is the sum of the power series
with coefficients `c m` (`hsum`), so `D` is analytic there (e.g. `HasFPowerSeriesOnBall` for
`FormalMultilinearSeries.ofScalars ℂ c`, radius `≥ r` by the convergence for every `‖u‖ < r`)
and in particular differentiable on the closed ball of radius `r₀ < r`.
`hasFPowerSeriesOnBall_of_differentiable_off_countable` gives the Cauchy power series of `D` on
the circle of radius `r₀`; uniqueness of coefficients
(`HasFPowerSeriesAt.eq_formalMultilinearSeries`) identifies `c m` with its `m`-th coefficient,
and `norm_cauchyPowerSeries_le` with `‖D‖ ≤ M` on the circle gives `‖c m‖ ≤ M r₀⁻¹ ^ m`.
(Alternatively: integrate the uniformly convergent series term by term against
`u ^ (-(m+1))` on the circle, `circleIntegral.integral_sub_zpow_of_ne`.) -/
private lemma ofScalars_radius_ge {c : ℕ → ℂ} {D : ℂ → ℂ} {r : ℝ} {r₁ : NNReal}
    (hr₁_lt : (r₁ : ℝ) < r) (hsum : ∀ u : ℂ, ‖u‖ < r → HasSum (fun m => c m * u ^ m) (D u)) :
    (r₁ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  have hu : ‖(r₁ : ℂ)‖ < r := by
    rw [Complex.norm_real]
    rwa [Real.norm_of_nonneg r₁.coe_nonneg]
  have h_tendsto := (hsum (r₁ : ℂ) hu).summable.tendsto_cofinite_zero.norm
  rw [Nat.cofinite_eq_atTop] at h_tendsto
  rw [norm_zero] at h_tendsto
  have h_eq : (fun n => ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r₁ : ℝ) ^ n) =
      (fun n => ‖c n * (r₁ : ℂ) ^ n‖) := by
    ext n
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r₁.coe_nonneg]
  rw [← h_eq] at h_tendsto
  exact (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto h_tendsto

private lemma ofScalars_hasFPowerSeriesOnBall {c : ℕ → ℂ} {D : ℂ → ℂ} {r : ℝ} {r₁ : NNReal}
    (hr₁_pos : 0 < r₁) (hr₁_lt : (r₁ : ℝ) < r)
    (hsum : ∀ u : ℂ, ‖u‖ < r → HasSum (fun m => c m * u ^ m) (D u)) :
    HasFPowerSeriesOnBall D (FormalMultilinearSeries.ofScalars ℂ c) 0 r₁ where
  r_le := ofScalars_radius_ge hr₁_lt hsum
  r_pos := ENNReal.coe_pos.2 hr₁_pos
  hasSum {y} hy := by
    rw [mem_eball_zero_iff] at hy
    have hy_norm : ‖y‖ < r := by
      have : ‖y‖₊ < r₁ := ENNReal.coe_lt_coe.1 hy
      exact (NNReal.coe_lt_coe.2 this).trans hr₁_lt
    have hs := hsum y hy_norm
    simp only [zero_add]
    convert hs using 2 with m
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma differentiableOn_closedBall_of_ofScalars {c : ℕ → ℂ} {D : ℂ → ℂ} {r r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hsum : ∀ u : ℂ, ‖u‖ < r → HasSum (fun m => c m * u ^ m) (D u)) :
    DifferentiableOn ℂ D (Metric.closedBall 0 r₀) := by
  have hr₁_pos : 0 < (r₀ + r) / 2 := by linarith
  have hr₁_lt : (r₀ + r) / 2 < r := by linarith
  let r₁ : NNReal := ⟨(r₀ + r) / 2, hr₁_pos.le⟩
  have h_series := ofScalars_hasFPowerSeriesOnBall (r₁ := r₁) hr₁_pos hr₁_lt hsum
  intro z hz
  have hz_norm : ‖z‖ ≤ r₀ := by
    simpa using Metric.mem_closedBall'.1 hz
  have hz_lt : z ∈ Metric.eball (0 : ℂ) (r₁ : ENNReal) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hz_norm.trans_lt (by change r₀ < (r₀ + r) / 2; linarith)
  have ha := h_series.analyticAt_of_mem hz_lt
  exact ha.differentiableAt.differentiableWithinAt

open scoped Real in
private lemma integral_norm_D_le {D : ℂ → ℂ} {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hdiff : DifferentiableOn ℂ D (Metric.closedBall 0 r₀))
    (hM : ∀ u : ℂ, ‖u‖ ≤ r₀ → ‖D u‖ ≤ M) :
    ∫ θ : ℝ in 0..2 * π, ‖D (circleMap 0 r₀ θ)‖ ≤ 2 * π * M := by
  have hab : 0 ≤ 2 * π := Real.two_pi_pos.le
  have h_circle : ∀ θ : ℝ, circleMap 0 r₀ θ ∈ Metric.closedBall 0 r₀ := fun θ => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hr₀]
  have hc : Continuous (fun θ => D (circleMap 0 r₀ θ)) :=
    hdiff.continuousOn.comp_continuous (continuous_circleMap 0 r₀) h_circle
  have hint : IntervalIntegrable (fun θ => ‖D (circleMap 0 r₀ θ)‖) MeasureTheory.volume 0 (2 * π) :=
    hc.norm.intervalIntegrable 0 (2 * π)
  have h_le : ∀ θ ∈ Set.Icc 0 (2 * π), ‖D (circleMap 0 r₀ θ)‖ ≤ M := fun θ _ => by
    apply hM
    rw [norm_circleMap_zero, abs_of_pos hr₀]
  have h_mono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const h_le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_mono
  exact h_mono

/-- Coefficients of a power series bounded by `M` on the closed disk of
radius `r₀` are at most `M / r₀ ^ m`. -/
theorem norm_coeff_le_of_hasSum {c : ℕ → ℂ} {D : ℂ → ℂ} {r r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ < r) (hsum : ∀ u : ℂ, ‖u‖ < r → HasSum (fun m => c m * u ^ m) (D u))
    (hM : ∀ u : ℂ, ‖u‖ ≤ r₀ → ‖D u‖ ≤ M) (m : ℕ) : ‖c m‖ ≤ M / r₀ ^ m := by
  have hdiff : DifferentiableOn ℂ D (Metric.closedBall 0 r₀) :=
    differentiableOn_closedBall_of_ofScalars hr₀ hr hsum
  let R₀ : NNReal := ⟨r₀, hr₀.le⟩
  have h_cauchy : HasFPowerSeriesOnBall D (cauchyPowerSeries D 0 r₀) 0 R₀ :=
    hdiff.hasFPowerSeriesOnBall (R := R₀) (NNReal.coe_pos.1 hr₀)
  have hr₁_pos : 0 < (r₀ + r) / 2 := by linarith
  have hr₁_lt : (r₀ + r) / 2 < r := by linarith
  let r₁ : NNReal := ⟨(r₀ + r) / 2, hr₁_pos.le⟩
  have h_series : HasFPowerSeriesOnBall D (FormalMultilinearSeries.ofScalars ℂ c) 0 r₁ :=
    ofScalars_hasFPowerSeriesOnBall (r₁ := r₁) hr₁_pos hr₁_lt hsum
  have heq_series : cauchyPowerSeries D 0 r₀ = FormalMultilinearSeries.ofScalars ℂ c :=
    h_cauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries h_series.hasFPowerSeriesAt
  have h_norm_eq : ‖c m‖ = ‖cauchyPowerSeries D 0 r₀ m‖ := by
    have h1 := congr_arg (‖· m‖) heq_series.symm
    rw [FormalMultilinearSeries.ofScalars_norm] at h1
    exact h1
  rw [h_norm_eq]
  have h_bound := norm_cauchyPowerSeries_le D 0 r₀ m
  have h_int := integral_norm_D_le hr₀ hdiff hM
  have h_int_bound : (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖D (circleMap 0 r₀ θ)‖ ≤ M := by
    have h1 : (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖D (circleMap 0 r₀ θ)‖ ≤ (2 * π)⁻¹ * (2 * π * M) :=
      mul_le_mul_of_nonneg_left h_int (inv_nonneg.2 Real.two_pi_pos.le)
    have h2 : (2 * π)⁻¹ * (2 * π * M) = M := by
      rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    exact h1.trans_eq h2
  have h_pow_nonneg : 0 ≤ r₀⁻¹ ^ m := by positivity
  have h_main : ((2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖D (circleMap 0 r₀ θ)‖) * |r₀|⁻¹ ^ m ≤ M / r₀ ^ m := by
    rw [abs_of_pos hr₀]
    have h3 := mul_le_mul_of_nonneg_right h_int_bound h_pow_nonneg
    have h4 : M * r₀⁻¹ ^ m = M / r₀ ^ m := by
      rw [inv_pow, ← div_eq_mul_inv]
    exact h3.trans_eq h4
  exact h_bound.trans h_main

end Hilbert16.AdditiveA
