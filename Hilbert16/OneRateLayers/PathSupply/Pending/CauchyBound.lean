import Mathlib.Analysis.Complex.CauchyIntegral
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Metric
open scoped Topology

/- Proof sketch. Cauchy's integral formula for iterated derivatives on the circle of radius `r`
(`DifferentiableOn.hasFPowerSeriesOnBall` / `Complex.iteratedDeriv_eq_…circleIntegral`, or the
power series coefficients `cauchyPowerSeries` with `norm_cauchyPowerSeries_le`): the `N`-th
derivative is `N! / (2πi) ∮ g(w) / (w - z₀)^(N+1) dw`, bounded by `N! · M / r^N`
(`circleIntegral.norm_integral_le_of_norm_le_const`). -/
/-- Cauchy estimates for iterated complex derivatives. -/
theorem norm_iteratedDeriv_le_of_closedBall {g : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall z₀ r)) (hM : ∀ z ∈ closedBall z₀ r, ‖g z‖ ≤ M)
    (N : ℕ) : ‖iteratedDeriv N g z₀‖ ≤ N.factorial * M / r ^ N := by
  have hformula := hg.circleIntegral_one_div_sub_center_pow_smul hr N
  have hpoint : ∀ w ∈ sphere z₀ r,
      ‖(1 / (w - z₀) ^ (N + 1) : ℂ) • g w‖ ≤ M / r ^ (N + 1) := by
    intro w hw
    have hw_norm : ‖w - z₀‖ = r := by
      simpa only [dist_eq_norm] using (Metric.mem_sphere.mp hw)
    have hkernel : ‖(1 / (w - z₀) ^ (N + 1) : ℂ)‖ = (r ^ (N + 1))⁻¹ := by
      simp [norm_pow, hw_norm]
    calc
      ‖(1 / (w - z₀) ^ (N + 1) : ℂ) • g w‖ =
          ‖(1 / (w - z₀) ^ (N + 1) : ℂ)‖ * ‖g w‖ := norm_smul _ _
      _ = ‖g w‖ * (r ^ (N + 1))⁻¹ := by rw [hkernel]; ring
      _ ≤ M * (r ^ (N + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right (hM w (sphere_subset_closedBall hw))
          (inv_nonneg.mpr (pow_nonneg hr.le _))
      _ = M / r ^ (N + 1) := by rw [div_eq_mul_inv]
  have hnormalized :=
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpoint
  have hscalar :
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ((2 * Real.pi * Complex.I) / (N.factorial : ℂ)) = (N.factorial : ℂ)⁻¹ := by
    field_simp [Complex.two_pi_I_ne_zero, Nat.factorial_ne_zero]
  have hrel :
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          (∮ w in C(z₀, r), (1 / (w - z₀) ^ (N + 1) : ℂ) • g w) =
        (N.factorial : ℂ)⁻¹ • iteratedDeriv N g z₀ := by
    rw [hformula, smul_smul, hscalar]
  have hderiv_inv :
      ‖(N.factorial : ℂ)⁻¹ • iteratedDeriv N g z₀‖ ≤ r * (M / r ^ (N + 1)) := by
    rw [← hrel]
    exact hnormalized
  have hderiv_div :
      ‖iteratedDeriv N g z₀‖ / (N.factorial : ℝ) ≤ r * (M / r ^ (N + 1)) := by
    simpa [norm_smul, norm_inv, div_eq_mul_inv, mul_comm] using hderiv_inv
  have hfac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hfac] at hderiv_div
  calc
    ‖iteratedDeriv N g z₀‖ ≤ (r * (M / r ^ (N + 1))) * (N.factorial : ℝ) := hderiv_div
    _ = N.factorial * M / r ^ N := by
      rw [pow_succ]
      field_simp [ne_of_gt hr]

end Hilbert16.OneRateLayers.PathSupply
