import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
/-! # Bounded ordinary derivatives near the real ray of a selected chart path -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- The Cauchy estimate for the first derivative of a function into `ComplexSpace n` that is
differentiable on a closed disc. -/
private theorem norm_deriv_le_of_closedBall {f : ℂ → ComplexSpace n} {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.closedBall c r))
    (hM : ∀ w ∈ Metric.sphere c r, ‖f w‖ ≤ M) : ‖deriv f c‖ ≤ M / r := by
  have hformula := hf.deriv_eq_smul_circleIntegral hr
  have hpoint : ∀ w ∈ Metric.sphere c r, ‖(1 / (w - c) ^ 2 : ℂ) • f w‖ ≤ M / r ^ 2 := by
    intro w hw
    have hw_norm : ‖w - c‖ = r := by
      simpa only [dist_eq_norm] using (Metric.mem_sphere.mp hw)
    have hkernel : ‖(1 / (w - c) ^ 2 : ℂ)‖ = (r ^ 2)⁻¹ := by
      simp [norm_pow, hw_norm]
    calc ‖(1 / (w - c) ^ 2 : ℂ) • f w‖ = ‖(1 / (w - c) ^ 2 : ℂ)‖ * ‖f w‖ := norm_smul _ _
      _ = ‖f w‖ * (r ^ 2)⁻¹ := by rw [hkernel]; ring
      _ ≤ M * (r ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (hM w hw) (inv_nonneg.mpr (pow_nonneg hr.le _))
      _ = M / r ^ 2 := by rw [div_eq_mul_inv]
  have hnormalized :=
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpoint
  rw [hformula, smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul] at hnormalized
  have hr0 : r ≠ 0 := hr.ne'
  calc ‖deriv f c‖ ≤ r * (M / r ^ 2) := hnormalized
    _ = r * M / (r * r) := by rw [mul_div_assoc, pow_two]
    _ = M / r := mul_div_mul_left M r hr0

/- Proof sketch. Apply `Cx.ordinary_near` to the open unit ball `U := Metric.ball germ 1` about
`germ := fun j => (b j : ℂ)`: it gives `S₀`, `δ₀ > 0` with `z ∈ Cx.region ∧ f z ∈ U` whenever
`S₀ < z.re` and `|z.im| < δ₀`. On that open half-strip `Ω` the function `f` is analytic
(`Cx.analytic`, `AnalyticOnNhd.mono`) and `‖f w‖ ≤ ‖germ‖ + 1`. Put `S := S₀ + δ₀ / 2`,
`δ := δ₀ / 2` and `r := δ₀ / 4`. For `S < z.re` and `|z.im| < δ` the closed disc of radius `r`
about `z` lies in `Ω` (`Re w > S₀ + δ₀ / 4`, `|Im w| < 3 δ₀ / 4`), so the Cauchy estimate for a
function differentiable on a neighbourhood of the closed disc (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`,
coordinatewise through the sup norm of `ComplexSpace n`, or for the vector-valued function directly) gives
`‖deriv f z‖ ≤ (‖germ‖ + 1) / r`. Take `D := 4 * (‖germ‖ + 1) / δ₀`.
source: 04-calculus.tex:46–62 (the controlled family's raw growth on its forward domain), 03-separation.tex:91–112 (the
selected path's ordinary function returns to the germ on a thin strip, `ordinary_near`).
constants: S = S₀ + δ₀/2, δ = δ₀/2, D = 4 (‖germ‖ + 1) / δ₀. -/
/-- The ordinary function of a selected chart path has a bounded derivative on a thin half-strip about the far real
ray: it returns to the germ there (`ChartPathContext.ordinary_near`), so the Cauchy estimates bound its derivative on a
half-strip of half the height.
Source: `04-calculus.tex:46–62`; `03-separation.tex:91–112`. -/
theorem ChartPathContext.deriv_bounded_near {P : FreePath F} {f : ℂ → ComplexSpace n}
    (Cx : ChartPathContext E P f) :
    ∃ S δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ z : ℂ, S < z.re → |z.im| < δ → ‖deriv f z‖ ≤ D := by
  set germ : ComplexSpace n := fun j => (b j : ℂ) with hgerm
  obtain ⟨S₀, δ₀, hδ₀, hnear⟩ := Cx.ordinary_near (Metric.ball germ 1) Metric.isOpen_ball
    (Metric.mem_ball_self one_pos)
  refine ⟨S₀ + δ₀ / 2, δ₀ / 2, 4 * (‖germ‖ + 1) / δ₀, by linarith, by positivity, ?_⟩
  intro z hzre hzim
  have hr : 0 < δ₀ / 4 := by linarith
  have hdisc : ∀ w ∈ Metric.closedBall z (δ₀ / 4), S₀ < w.re ∧ |w.im| < δ₀ := by
    intro w hw
    have hd : ‖w - z‖ ≤ δ₀ / 4 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 : |(w - z).re| ≤ δ₀ / 4 := (Complex.abs_re_le_norm _).trans hd
    have h2 : |(w - z).im| ≤ δ₀ / 4 := (Complex.abs_im_le_norm _).trans hd
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    have h1' := neg_abs_le (w.re - z.re)
    have h3 : |w.im| ≤ |w.im - z.im| + |z.im| := by
      have := abs_add_le (w.im - z.im) z.im
      rwa [sub_add_cancel] at this
    constructor
    · linarith
    · linarith
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall z (δ₀ / 4)) := by
    intro w hw
    exact ((Cx.analytic w (hnear w (hdisc w hw).1 (hdisc w hw).2).1).differentiableAt).differentiableWithinAt
  have hbound : ∀ w ∈ Metric.sphere z (δ₀ / 4), ‖f w‖ ≤ ‖germ‖ + 1 := by
    intro w hw
    have hw' := Metric.sphere_subset_closedBall hw
    have hfw := (hnear w (hdisc w hw').1 (hdisc w hw').2).2
    rw [Metric.mem_ball, dist_eq_norm] at hfw
    calc ‖f w‖ = ‖(f w - germ) + germ‖ := by rw [sub_add_cancel]
      _ ≤ ‖f w - germ‖ + ‖germ‖ := norm_add_le _ _
      _ ≤ ‖germ‖ + 1 := by linarith
  calc ‖deriv f z‖ ≤ (‖germ‖ + 1) / (δ₀ / 4) :=
        norm_deriv_le_of_closedBall hr hdiff hbound
    _ = 4 * (‖germ‖ + 1) / δ₀ := by rw [div_div_eq_mul_div]; ring

end Hilbert16.OneRateLayers.PathSupply
