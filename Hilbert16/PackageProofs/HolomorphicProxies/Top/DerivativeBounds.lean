import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.AnalyticSubtraction
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Uniform derivative bounds for the power correction and bias

Source: 02-flags.tex:355–360,389–404,510–553,636–697;
03-separation.tex:117–120,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The derivative multiplier of a scale with its inverse-logarithmic
power subtracted. -/
noncomputable def powerBarrierDerivativeFactor (K : ℝ) (M : ℂ) : ℂ :=
  1 - inverseLogPower K M + (K : ℂ) * inverseLogPower K M / M

/-- The derivative multiplier stays within one eighth of one, uniformly
in the power and the positive logarithmic coordinate. -/
theorem norm_powerBarrierDerivativeFactor_sub_one_le {K : ℝ} {M : ℂ}
    (hK : 1 ≤ K) (hKupper : K ≤ 4) (hM : 16 ≤ M.re) :
    ‖powerBarrierDerivativeFactor K M - 1‖ ≤ 1 / 8 := by
  have hnorm : (16 : ℝ) ≤ ‖M‖ := hM.trans (Complex.re_le_norm M)
  have hnormpos : 0 < ‖M‖ := by linarith
  have hinv : ‖M‖⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div, div_le_iff₀ hnormpos]
    linarith
  have hpower := norm_inverseLogPower_le hK hM
  have heq : powerBarrierDerivativeFactor K M - 1 =
      -inverseLogPower K M + (K : ℂ) * inverseLogPower K M / M := by
    unfold powerBarrierDerivativeFactor
    ring
  rw [heq]
  calc
    _ ≤ ‖inverseLogPower K M‖ + K * ‖inverseLogPower K M‖ * ‖M‖⁻¹ := by
      simpa only [norm_neg, norm_div, norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ K),
        div_eq_mul_inv, norm_inv] using norm_add_le (-inverseLogPower K M)
          ((K : ℂ) * inverseLogPower K M / M)
    _ ≤ (1 / 16 : ℝ) + (4 * (1 / 16)) * (1 / 16) :=
      add_le_add hpower (mul_le_mul
        (mul_le_mul hKupper hpower (norm_nonneg _) (by norm_num))
        hinv (inv_nonneg.mpr (norm_nonneg _)) (by norm_num))
    _ ≤ 1 / 8 := by norm_num

/-- A bounded analytic bias has a uniform derivative bound one unit
inside its bounded half-plane, with no angular-cut distance involved. -/
theorem norm_deriv_bias_le_two {bias : ℂ → ℂ} {cutFloor : ℝ}
    (hfloor : 0 ≤ cutFloor) (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    {z : ℂ} (hz : cutFloor + 1 ≤ z.re) : ‖deriv bias z‖ ≤ 2 := by
  have hdisc : Metric.closedBall z (1 / 2 : ℝ) ⊆ {w : ℂ | -1 < w.re} := by
    intro w hw
    have hd : ‖w - z‖ ≤ (1 / 2 : ℝ) := mem_closedBall_iff_norm.mp hw
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans hd)).1
    simp only [Complex.sub_re] at hreal
    change -1 < w.re
    linarith
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z (1 / 2 : ℝ)) : ‖bias w‖ ≤ 1 := by
    apply hbounded
    have hd : ‖w - z‖ = (1 / 2 : ℝ) := mem_sphere_iff_norm.mp hw
    have hreal := (abs_le.mp (by simpa only [hd] using Complex.abs_re_le_norm (w - z))).1
    simp only [Complex.sub_re] at hreal
    linarith
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2)
    (hbias.differentiableOn.diffContOnCl_ball hdisc) hcircle
  norm_num at hd ⊢
  exact hd

/-- The real part of a holomorphic function has the expected signed
vertical derivative in either lateral determination. -/
theorem hasDerivAt_re_atHeight {f : ℂ → ℂ} {f' : ℂ} (sign : Bool) (u v : ℝ)
    (hf : HasDerivAt f f' (atHeight sign u v)) :
    HasDerivAt (fun t : ℝ => (f (atHeight sign u t)).re)
      (-lateralSign sign * f'.im) v := by
  let coordinate : ℂ → ℂ := fun w => (u : ℂ) + Complex.I * ((lateralSign sign : ℂ) * w)
  have hc : HasDerivAt coordinate (Complex.I * (lateralSign sign : ℂ)) (v : ℂ) := by
    simpa only [coordinate, mul_assoc, mul_one, id_eq] using!
      ((hasDerivAt_id (v : ℂ)).const_mul (Complex.I * (lateralSign sign : ℂ))).const_add (u : ℂ)
  have hpoint : coordinate (v : ℂ) = atHeight sign u v := by
    simp only [coordinate, atHeight]
  rw [← hpoint] at hf
  have hd := (hf.comp (v : ℂ) hc).real_of_complex
  cases sign <;> simpa [coordinate, atHeight, lateralSign, Complex.mul_re, Complex.mul_im] using hd

end Hilbert16.PackageProofs.HolomorphicProxies
