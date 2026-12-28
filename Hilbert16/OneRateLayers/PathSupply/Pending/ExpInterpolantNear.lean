import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

private lemma re_neg_sq_gauss (z : ℂ) (a δ : ℝ) :
    (-((δ : ℂ) * (z - a)) ^ 2).re = δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2 := by
  have h1 : ((δ : ℂ) * (z - a)).re = δ * (z.re - a) := by
    rw [Complex.mul_re]; simp
  have h2 : ((δ : ℂ) * (z - a)).im = δ * z.im := by
    rw [Complex.mul_im]; simp
  rw [sq, Complex.neg_re, Complex.mul_re, h1, h2]
  ring

/-- On the strip `|im| < 1` the Gaussian factor is at most `exp (δ²)` times the damping in
the real direction. -/
private lemma norm_gauss_le {δ : ℝ} {z : ℂ} {a : ℝ} (hv : |z.im| < 1) :
    ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖
      ≤ Real.exp (δ ^ 2) * Real.exp (-(δ ^ 2 * (z.re - a) ^ 2)) := by
  rw [Complex.norm_exp, re_neg_sq_gauss]
  have him2 : z.im ^ 2 ≤ 1 := by
    have h := abs_lt.mp hv
    nlinarith [h.1, h.2]
  have hstep : δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2
      ≤ δ ^ 2 + -(δ ^ 2 * (z.re - a) ^ 2) := by
    nlinarith [sq_nonneg δ, him2]
  calc Real.exp (δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2)
      ≤ Real.exp (δ ^ 2 + -(δ ^ 2 * (z.re - a) ^ 2)) := Real.exp_le_exp.mpr hstep
    _ = Real.exp (δ ^ 2) * Real.exp (-(δ ^ 2 * (z.re - a) ^ 2)) := Real.exp_add _ _

/- Proof. Write `t := z.re - a` and `v := z.im`. By `Complex.norm_exp`, the norm of the Gaussian
factor is `exp (δ² v² - δ² t²)`: the real part of `-(δ (t + i v))²` is `δ² v² - δ² t²`. Hence on
`|v| < 1` it is at most `exp (δ²) * exp (-δ² t²)`, and the sup norm over the `n` coordinates gives
`‖expInterpolant b x δ a z - b‖ ≤ ‖x - b‖ * exp (δ²) * exp (-δ² t²)`. Take `ε > 0` with
`Metric.ball b ε ⊆ U` and `T` with `‖x - b‖ * exp (δ²) * exp (-δ² t²) < ε` for `t ≥ T`; then every
`z` with `z.re > a + max T 0` and `|z.im| < 1` lies in the ball around `b`. -/
/-- The interpolant returns to the germ uniformly on the strip of half width one. -/
theorem expInterpolant_near {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ) (a : ℝ)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    ∃ S : ℝ, ∀ z : ℂ, S < z.re → |z.im| < 1 → expInterpolant b x δ a z ∈ U := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU _ hb
  set B : ℝ := ‖x - b‖ * Real.exp (δ ^ 2) with hBdef
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have htend : Tendsto (fun t : ℝ => B * Real.exp (-(δ ^ 2 * t ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => δ ^ 2 * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hδ2 (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun t : ℝ => -(δ ^ 2 * t ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h3 : Tendsto (fun t : ℝ => Real.exp (-(δ ^ 2 * t ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2
    simpa using h3.const_mul B
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (htend.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < ε from hε)))
  refine ⟨a + max T 0, ?_⟩
  intro z hz hv
  have hzT : T ≤ z.re - a := by
    have hmax : max T 0 < z.re - a := by linarith
    exact le_of_lt (lt_of_le_of_lt (le_max_left T 0) hmax)
  have hnorm : ‖expInterpolant b x δ a z - (fun j => (b j : ℂ))‖
      ≤ B * Real.exp (-(δ ^ 2 * (z.re - a) ^ 2)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hcomp : expInterpolant b x δ a z j - (b j : ℂ)
        = ((x j - b j : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) := by
      simp [expInterpolant]
    change ‖expInterpolant b x δ a z j - (b j : ℂ)‖ ≤ _
    rw [hcomp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |x j - b j| ≤ ‖x - b‖ := by
      simpa [Pi.sub_apply] using norm_le_pi_norm (x - b) j
    have h2 := norm_gauss_le (δ := δ) hv (a := a) (z := z)
    calc |x j - b j| * ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖
        ≤ ‖x - b‖ * ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖ := by gcongr
      _ ≤ ‖x - b‖ * (Real.exp (δ ^ 2) * Real.exp (-(δ ^ 2 * (z.re - a) ^ 2))) := by
          gcongr
      _ = B * Real.exp (-(δ ^ 2 * (z.re - a) ^ 2)) := by rw [hBdef]; ring
  have hlt : ‖expInterpolant b x δ a z - (fun j => (b j : ℂ))‖ < ε :=
    lt_of_le_of_lt hnorm (hT (z.re - a) hzT)
  exact hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))

end Hilbert16.OneRateLayers.PathSupply
