import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.InwardBias
/-!
The inverse-logarithmic derivative factor is uniformly close to one.
Fixed disks in the bias half-plane control its derivative independently
of the old side, giving the signed derivative estimate for the final
exponential scale. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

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

/-- A first-quadrant exponential with a substantial imaginary component
retains its signed derivative after the inverse-logarithmic correction
and a small analytic bias derivative. -/
theorem signed_im_biased_power_derivative_pos {K : ℝ} {L bias bias' : ℂ} (sign : Bool)
    (hK : 1 ≤ K) (hKupper : K ≤ 4) (hL : 17 ≤ L.re)
    (hphaseNonneg : 0 ≤ lateralSign sign * L.im) (hphase : |L.im| ≤ 2)
    (hscaleReal : 0 ≤ (Complex.exp L).re)
    (hscaleImag : ‖Complex.exp L‖ / 2 ≤ lateralSign sign * (Complex.exp L).im)
    (hsmall : ‖bias‖ ≤ 1) (hderiv : ‖bias'‖ ≤ 2) :
    0 < lateralSign sign *
      (((Complex.exp L * L - bias') * powerBarrierDerivativeFactor K
        (subtractiveLogLift L bias)).im) := by
  have hrelative : ‖bias‖ / Real.exp L.re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L.re]
  have hlift : ‖subtractiveLogLift L bias - L‖ ≤ 1 := by
    apply (subtractiveLogLift_properties hrelative).2.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L.re]
  have hM : 16 ≤ (subtractiveLogLift L bias).re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlift)).1
    simp only [Complex.sub_re] at h
    linarith
  let D := powerBarrierDerivativeFactor K (subtractiveLogLift L bias)
  let T := Complex.exp L * L
  have hD : ‖D - 1‖ ≤ 1 / 8 := norm_powerBarrierDerivativeFactor_sub_one_le hK hKupper hM
  have hDnorm : ‖D‖ ≤ 2 := by
    have h := norm_add_le (D - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hLnorm : ‖L‖ ≤ 2 * L.re := by
    calc
      ‖L‖ ≤ |L.re| + |L.im| := Complex.norm_le_abs_re_add_abs_im L
      _ ≤ L.re + 2 := by rw [abs_of_nonneg (by linarith : 0 ≤ L.re)]; linarith
      _ ≤ 2 * L.re := by linarith
  have hTnorm : ‖T‖ ≤ 2 * (‖Complex.exp L‖ * L.re) := by
    dsimp only [T]
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hLnorm (norm_nonneg (Complex.exp L))]
  have hTimag : ‖Complex.exp L‖ * L.re / 2 ≤ lateralSign sign * T.im := by
    have hproduct := mul_nonneg hscaleReal hphaseNonneg
    have hbound := mul_le_mul_of_nonneg_right hscaleImag (by linarith : 0 ≤ L.re)
    dsimp only [T]
    rw [Complex.mul_im]
    nlinarith
  have heq : (T - bias') * D - T = T * (D - 1) - bias' * D := by ring
  have herr : ‖(T - bias') * D - T‖ ≤ (‖Complex.exp L‖ * L.re) / 4 + 4 := by
    rw [heq]
    calc
      _ ≤ ‖T‖ * ‖D - 1‖ + ‖bias'‖ * ‖D‖ := by
        simpa only [norm_mul] using norm_sub_le (T * (D - 1)) (bias' * D)
      _ ≤ ‖T‖ * (1 / 8) + 2 * 2 := add_le_add
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
        (mul_le_mul hderiv hDnorm (norm_nonneg _) (by norm_num))
      _ ≤ (‖Complex.exp L‖ * L.re) / 4 + 4 := by linarith
  have him : |lateralSign sign * (((T - bias') * D - T).im)| ≤
      ‖(T - bias') * D - T‖ := by
    cases sign <;> simpa only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul,
      neg_one_mul, abs_neg] using Complex.abs_im_le_norm ((T - bias') * D - T)
  have hlower := (abs_le.mp (him.trans herr)).1
  simp only [Complex.sub_im] at hlower
  have hmass : 16 < ‖Complex.exp L‖ * L.re := by
    rw [Complex.norm_exp]
    nlinarith [Real.add_one_le_exp L.re]
  change 0 < lateralSign sign * (((T - bias') * D).im)
  nlinarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_powerBarrierDerivativeFactor_sub_one_le
#print axioms Hilbert16.Separation.norm_deriv_bias_le_two
#print axioms Hilbert16.Separation.hasDerivAt_re_atHeight
#print axioms Hilbert16.Separation.signed_im_biased_power_derivative_pos
