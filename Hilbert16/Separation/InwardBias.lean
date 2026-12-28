import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.VanishingMajorant
/-!
A small positive-real subtraction from an exponential has a compatible
logarithm and decreases its real power barrier. The quantitative estimate
keeps the power in the closed interval from two to four, including the lower
endpoint, as needed for inward proxy sides in §3, lines 422–433.
-/

open Set

namespace Hilbert16.Separation

/-- The reciprocal real power of a complex logarithmic coordinate. -/
noncomputable def inverseLogPower (K : ℝ) (L : ℂ) : ℂ :=
  Complex.exp (-(K : ℂ) * Complex.log L)

/-- The inverse power is uniformly small far inside the positive half-plane. -/
theorem norm_inverseLogPower_le {K : ℝ} {L : ℂ} (hK : 1 ≤ K) (hL : 16 ≤ L.re) :
    ‖inverseLogPower K L‖ ≤ 1 / 16 := by
  have hnorm : (16 : ℝ) ≤ ‖L‖ := hL.trans (Complex.re_le_norm L)
  have hlogNonneg : 0 ≤ Real.log ‖L‖ := Real.log_nonneg (by linarith)
  have hlog : Real.log 16 ≤ Real.log ‖L‖ := Real.log_le_log (by norm_num) hnorm
  have hproduct : Real.log 16 ≤ K * Real.log ‖L‖ := by nlinarith
  rw [inverseLogPower, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.log_re]
  calc
    _ ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private theorem hasDerivAt_inverseLogPower (K : ℝ) {L : ℂ} (hL : 0 < L.re) :
    HasDerivAt (inverseLogPower K)
      (inverseLogPower K L * (-(K : ℂ) * L⁻¹)) L := by
  exact ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hL))).const_mul
    (-(K : ℂ))).cexp

private theorem inverseLogPower_derivative_norm_le {K : ℝ} {L : ℂ}
    (hK : 1 ≤ K) (hKupper : K ≤ 4) (hL : 16 ≤ L.re) :
    ‖inverseLogPower K L * (-(K : ℂ) * L⁻¹)‖ ≤ 1 / 64 := by
  have hnorm : (16 : ℝ) ≤ ‖L‖ := hL.trans (Complex.re_le_norm L)
  have hnormpos : 0 < ‖L‖ := by linarith
  have hinv : ‖L‖⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div, div_le_iff₀ hnormpos]
    linarith
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (by linarith : 0 ≤ K), norm_inv]
  calc
    _ ≤ (1 / 16 : ℝ) * (4 * (1 / 16)) := mul_le_mul (norm_inverseLogPower_le hK hL)
      (mul_le_mul hKupper hinv (inv_nonneg.mpr (norm_nonneg _)) (by norm_num))
      (mul_nonneg (by linarith) (inv_nonneg.mpr (norm_nonneg _))) (by norm_num)
    _ = 1 / 64 := by norm_num

/-- The inverse power is uniformly Lipschitz on a fixed positive half-plane,
with one constant for all powers between one and four. -/
theorem norm_inverseLogPower_sub_le {K : ℝ} {L M : ℂ}
    (hK : 1 ≤ K) (hKupper : K ≤ 4) (hL : 16 ≤ L.re) (hM : 16 ≤ M.re) :
    ‖inverseLogPower K M - inverseLogPower K L‖ ≤ (1 / 64 : ℝ) * ‖M - L‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | 16 ≤ z.re})
    (fun z hz => (hasDerivAt_inverseLogPower K (by change 16 ≤ z.re at hz; linarith)).hasDerivWithinAt)
    (fun z hz => inverseLogPower_derivative_norm_le hK hKupper hz)
    (convex_halfSpace_re_ge 16) hL hM

/-- The compatible logarithm after subtracting a small absolute bias. -/
noncomputable def subtractiveLogLift (L bias : ℂ) : ℂ :=
  L + Complex.log (1 - bias / Complex.exp L)

/-- Small relative subtraction preserves the exponential identity and
controls the absolute change in the lifted logarithm. -/
theorem subtractiveLogLift_properties {L bias : ℂ}
    (hsmall : ‖bias‖ / Real.exp L.re ≤ 1 / 2) :
    Complex.exp (subtractiveLogLift L bias) = Complex.exp L - bias ∧
      ‖subtractiveLogLift L bias - L‖ ≤ 2 * ‖bias‖ / Real.exp L.re := by
  let q := 1 - bias / Complex.exp L
  have hqnorm : ‖q - 1‖ = ‖bias‖ / Real.exp L.re := by
    have heq : q - 1 = -bias / Complex.exp L := by dsimp only [q]; ring
    rw [heq, norm_div, norm_neg, Complex.norm_exp]
  have hq : ‖q - 1‖ ≤ (1 : ℝ) / 2 := by rwa [hqnorm]
  have hslit : q ∈ Complex.slitPlane := by
    have heq : 1 + (q - 1) = q := by ring
    rw [← heq]
    exact Complex.mem_slitPlane_of_norm_lt_one (hq.trans_lt (by norm_num))
  constructor
  · change Complex.exp (L + Complex.log q) = _
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
    dsimp only [q]
    field_simp
  · change ‖L + Complex.log q - L‖ ≤ _
    rw [add_sub_cancel_left]
    simpa only [hqnorm, mul_div_assoc] using norm_log_le_two_mul_norm_sub_one hq

/-- A continuous small subtraction gives a continuous compatible lift,
including at points on a boundary of the working domain. -/
theorem continuousAt_subtractiveLogLift {L bias : ℂ → ℂ} {z : ℂ}
    (hL : ContinuousAt L z) (hbias : ContinuousAt bias z)
    (hsmall : ‖bias z‖ / Real.exp (L z).re ≤ 1 / 2) :
    ContinuousAt (fun w => subtractiveLogLift (L w) (bias w)) z := by
  have hq : ‖(1 - bias z / Complex.exp (L z)) - 1‖ ≤ (1 : ℝ) / 2 := by
    have heq : (1 : ℂ) - bias z / Complex.exp (L z) - 1 =
        -(bias z / Complex.exp (L z)) := by ring
    rwa [heq, norm_neg, norm_div, Complex.norm_exp]
  have hslit : 1 - bias z / Complex.exp (L z) ∈ Complex.slitPlane := by
    have heq : (1 : ℂ) + ((1 - bias z / Complex.exp (L z)) - 1) =
        1 - bias z / Complex.exp (L z) := by ring
    rw [← heq]
    exact Complex.mem_slitPlane_of_norm_lt_one (hq.trans_lt (by norm_num))
  exact hL.add ((continuousAt_const.sub
    (hbias.div hL.cexp (Complex.exp_ne_zero _))).clog hslit)

/-- The scale part of the power barrier, before its later-rate sum. -/
noncomputable def scalePowerBarrier (scale logarithm : ℂ) (K : ℝ) : ℂ :=
  scale - scale / Complex.exp ((K : ℂ) * Complex.log logarithm)

/-- An arbitrary small absolute subtraction has a compatible logarithm
and a barrier residual bounded by one eighth of its norm. -/
theorem scalePowerBarrier_subtractive_control {L bias : ℂ} {K : ℝ}
    (hL : 17 ≤ L.re) (hK : 2 ≤ K) (hKupper : K ≤ 4)
    (hbias : ‖bias‖ ≤ 1) :
    Complex.exp (subtractiveLogLift L bias) = Complex.exp L - bias ∧
      ‖subtractiveLogLift L bias - L‖ ≤ 2 * ‖bias‖ / Real.exp L.re ∧
      ‖scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
          scalePowerBarrier (Complex.exp L) L K + bias‖ ≤ ‖bias‖ / 8 := by
  have hEpos := Real.exp_pos L.re
  have hE : 2 ≤ Real.exp L.re := by linarith [Real.add_one_le_exp L.re]
  have hsmall : ‖bias‖ / Real.exp L.re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ hEpos]
    linarith
  obtain ⟨hidentity, hlift⟩ := subtractiveLogLift_properties hsmall
  have hliftOne : ‖subtractiveLogLift L bias - L‖ ≤ 1 := by
    apply hlift.trans
    rw [div_le_one hEpos]
    linarith
  have hnew : 16 ≤ (subtractiveLogLift L bias).re := by
    have h := (Complex.abs_re_le_norm _).trans hliftOne
    simp only [Complex.sub_re] at h
    have hlow := (abs_le.mp h).1
    linarith
  have hpower := norm_inverseLogPower_le (show 1 ≤ K by linarith) hnew
  have hdifference : ‖inverseLogPower K L - inverseLogPower K (subtractiveLogLift L bias)‖ ≤
      (1 / 64 : ℝ) * ‖subtractiveLogLift L bias - L‖ := by
    rw [norm_sub_rev]
    exact norm_inverseLogPower_sub_le (by linarith) hKupper (by linarith) hnew
  let delta := scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
    scalePowerBarrier (Complex.exp L) L K + bias
  have hdelta : delta = bias * inverseLogPower K (subtractiveLogLift L bias) +
      Complex.exp L * (inverseLogPower K L - inverseLogPower K (subtractiveLogLift L bias)) := by
    dsimp only [delta, scalePowerBarrier]
    simp only [inverseLogPower, neg_mul, Complex.exp_neg, div_eq_mul_inv]
    ring
  have hbound : ‖delta‖ ≤ ‖bias‖ / 8 := by
    rw [hdelta]
    calc
      _ ≤ ‖bias * inverseLogPower K (subtractiveLogLift L bias)‖ +
          ‖Complex.exp L * (inverseLogPower K L - inverseLogPower K (subtractiveLogLift L bias))‖ :=
        norm_add_le _ _
      _ = ‖bias‖ * ‖inverseLogPower K (subtractiveLogLift L bias)‖ +
          Real.exp L.re * ‖inverseLogPower K L - inverseLogPower K (subtractiveLogLift L bias)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_exp]
      _ ≤ ‖bias‖ * (1 / 16) + Real.exp L.re * ((1 / 64) * ‖subtractiveLogLift L bias - L‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hpower (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hdifference hEpos.le)
      _ ≤ ‖bias‖ * (1 / 16) + Real.exp L.re * ((1 / 64) * (2 * ‖bias‖ / Real.exp L.re)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlift (by norm_num)) hEpos.le)
      _ = (3 / 32 : ℝ) * ‖bias‖ := by field_simp; ring
      _ ≤ ‖bias‖ / 8 := by nlinarith [norm_nonneg bias]
  exact ⟨hidentity, hlift, hbound⟩

/-- Small absolute scale corrections change the power barrier by at most
twice their norm, without a sector assumption. -/
theorem norm_scalePowerBarrier_subtractive_sub_le {L bias : ℂ} {K : ℝ}
    (hL : 17 ≤ L.re) (hK : 2 ≤ K) (hKupper : K ≤ 4) (hbias : ‖bias‖ ≤ 1) :
    ‖scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
      scalePowerBarrier (Complex.exp L) L K‖ ≤ 2 * ‖bias‖ := by
  have h := (scalePowerBarrier_subtractive_control hL hK hKupper hbias).2.2
  have heq : scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
      scalePowerBarrier (Complex.exp L) L K =
      (scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
        scalePowerBarrier (Complex.exp L) L K + bias) - bias := by ring
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith [norm_nonneg bias])

/-- A sector-controlled absolute subtraction decreases the real barrier
by at least three quarters of its positive real part. The compatible
logarithm keeps the exact exponential identity. -/
theorem scalePowerBarrier_subtractive_decrease {L bias : ℂ} {K : ℝ}
    (hL : 17 ≤ L.re) (hK : 2 ≤ K) (hKupper : K ≤ 4)
    (hbias : ‖bias‖ ≤ 1) (hsector : ‖bias‖ ≤ 2 * bias.re) :
    Complex.exp (subtractiveLogLift L bias) = Complex.exp L - bias ∧
      ‖subtractiveLogLift L bias - L‖ ≤ 2 * ‖bias‖ / Real.exp L.re ∧
      ‖scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
          scalePowerBarrier (Complex.exp L) L K + bias‖ ≤ ‖bias‖ / 8 ∧
      (scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K).re ≤
        (scalePowerBarrier (Complex.exp L) L K).re - (3 / 4 : ℝ) * bias.re := by
  obtain ⟨hidentity, hlift, hbound⟩ :=
    scalePowerBarrier_subtractive_control hL hK hKupper hbias
  refine ⟨hidentity, hlift, hbound, ?_⟩
  let delta := scalePowerBarrier (Complex.exp L - bias) (subtractiveLogLift L bias) K -
    scalePowerBarrier (Complex.exp L) L K + bias
  have hreal := (Complex.re_le_norm delta).trans hbound
  dsimp only [delta] at hreal
  simp only [Complex.add_re, Complex.sub_re] at hreal
  linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_inverseLogPower_le
#print axioms Hilbert16.Separation.norm_inverseLogPower_sub_le
#print axioms Hilbert16.Separation.subtractiveLogLift_properties
#print axioms Hilbert16.Separation.continuousAt_subtractiveLogLift
#print axioms Hilbert16.Separation.scalePowerBarrier_subtractive_control
#print axioms Hilbert16.Separation.norm_scalePowerBarrier_subtractive_sub_le
#print axioms Hilbert16.Separation.scalePowerBarrier_subtractive_decrease
