import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
Analyticity and exact derivatives of small subtractive logarithm lifts and
power barriers on their actual domains.
Source: 03-separation.tex:413–433.
-/

open Set Filter
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.HolomorphicProxies

/-- The relative argument of a small subtractive lift stays in the
principal logarithm's analytic domain. -/
theorem subtractiveLogLift_argument_mem_slitPlane {L bias : ℂ}
    (hsmall : ‖bias‖ / Real.exp L.re ≤ 1 / 2) :
    1 - bias / Complex.exp L ∈ Complex.slitPlane := by
  have hq : ‖(1 - bias / Complex.exp L) - 1‖ ≤ (1 : ℝ) / 2 := by
    have heq : (1 : ℂ) - bias / Complex.exp L - 1 =
        -(bias / Complex.exp L) := by ring
    rwa [heq, norm_neg, norm_div, Complex.norm_exp]
  have heq : (1 : ℂ) + ((1 - bias / Complex.exp L) - 1) =
      1 - bias / Complex.exp L := by ring
  rw [← heq]
  exact Complex.mem_slitPlane_of_norm_lt_one (hq.trans_lt (by norm_num))

/-- An analytic small subtraction has an analytic compatible lift,
also at points outside an earlier working cut. -/
theorem analyticAt_subtractiveLogLift {L bias : ℂ → ℂ} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (hbias : AnalyticAt ℂ bias z)
    (hsmall : ‖bias z‖ / Real.exp (L z).re ≤ 1 / 2) :
    AnalyticAt ℂ (fun w => subtractiveLogLift (L w) (bias w)) z := by
  exact hL.add ((analyticAt_const.sub
    (hbias.div hL.cexp (Complex.exp_ne_zero _))).clog
      (subtractiveLogLift_argument_mem_slitPlane hsmall))

/-- The derivative of the compatible lift is the logarithmic derivative
of the actual subtracted exponential. -/
theorem hasDerivAt_subtractiveLogLift {L bias : ℂ → ℂ} {z L' bias' : ℂ}
    (hL : HasDerivAt L L' z) (hbias : HasDerivAt bias bias' z)
    (hsmall : ‖bias z‖ / Real.exp (L z).re ≤ 1 / 2) :
    HasDerivAt (fun w => subtractiveLogLift (L w) (bias w))
      ((Complex.exp (L z) * L' - bias') / (Complex.exp (L z) - bias z)) z := by
  have hslit := subtractiveLogLift_argument_mem_slitPlane hsmall
  have hq := Complex.slitPlane_ne_zero hslit
  have hE := Complex.exp_ne_zero (L z)
  have hS : Complex.exp (L z) - bias z ≠ 0 := by
    intro h
    apply hq
    rw [sub_eq_zero.mp h, div_self (by simpa only [← sub_eq_zero.mp h] using hE), sub_self]
  have hd := hL.add (((hasDerivAt_const z (1 : ℂ)).sub
    (hbias.div hL.cexp hE)).clog hslit)
  apply hd.congr_deriv
  dsimp only [Pi.sub_apply, Pi.div_apply]
  field_simp [hE, hS, hq]
  ring

/-- Positive logarithmic floors and a small absolute bias keep the
lifted logarithm in the positive half-plane. -/
theorem subtractiveLogLift_re_pos {L bias : ℂ}
    (hL : 3 ≤ L.re) (hbias : ‖bias‖ ≤ 1) :
    0 < (subtractiveLogLift L bias).re := by
  have hsmall : ‖bias‖ / Real.exp L.re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L.re]
  have hone : ‖subtractiveLogLift L bias - L‖ ≤ 1 := by
    apply (subtractiveLogLift_properties hsmall).2.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L.re]
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hone)).1
  simp only [Complex.sub_re] at h
  linarith

/-- The biased power barrier is analytic wherever the original analytic
logarithm has a positive floor and the analytic bias is small. -/
theorem analyticAt_scalePowerBarrier_subtractive {L bias : ℂ → ℂ} {z : ℂ} (K : ℝ)
    (hL : AnalyticAt ℂ L z) (hbias : AnalyticAt ℂ bias z)
    (hfloor : 3 ≤ (L z).re) (hsmall : ‖bias z‖ ≤ 1) :
    AnalyticAt ℂ (fun w => scalePowerBarrier (Complex.exp (L w) - bias w)
      (subtractiveLogLift (L w) (bias w)) K) z := by
  have hrelative : ‖bias z‖ / Real.exp (L z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (L z).re]
  have hlift := analyticAt_subtractiveLogLift hL hbias hrelative
  have hslit := Complex.mem_slitPlane_iff.mpr
    (Or.inl (subtractiveLogLift_re_pos hfloor hsmall))
  have hden : AnalyticAt ℂ (fun w => Complex.exp
      ((K : ℂ) * Complex.log (subtractiveLogLift (L w) (bias w)))) z :=
    (analyticAt_const.mul (hlift.clog hslit)).cexp
  have hscale := hL.cexp.sub hbias
  exact hscale.sub (hscale.div hden (Complex.exp_ne_zero _))

/-- The derivative separates into the actual biased scale derivative
and a uniformly small inverse-logarithmic multiplier. -/
theorem hasDerivAt_scalePowerBarrier_subtractive {L bias : ℂ → ℂ} {z L' bias' : ℂ}
    (K : ℝ) (hL : HasDerivAt L L' z) (hbias : HasDerivAt bias bias' z)
    (hfloor : 3 ≤ (L z).re) (hsmall : ‖bias z‖ ≤ 1) :
    HasDerivAt (fun w => scalePowerBarrier (Complex.exp (L w) - bias w)
      (subtractiveLogLift (L w) (bias w)) K)
      ((Complex.exp (L z) * L' - bias') *
        (1 - inverseLogPower K (subtractiveLogLift (L z) (bias z)) +
          (K : ℂ) * inverseLogPower K (subtractiveLogLift (L z) (bias z)) /
            subtractiveLogLift (L z) (bias z))) z := by
  have hrelative : ‖bias z‖ / Real.exp (L z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (L z).re]
  have hlift := hasDerivAt_subtractiveLogLift hL hbias hrelative
  have hpositive := subtractiveLogLift_re_pos hfloor hsmall
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl hpositive)
  have hM : subtractiveLogLift (L z) (bias z) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hS : Complex.exp (L z) - bias z ≠ 0 := by
    rw [← (subtractiveLogLift_properties hrelative).1]
    exact Complex.exp_ne_zero _
  have hinverse := ((hlift.clog hslit).const_mul (-(K : ℂ))).cexp
  have hscale := hL.cexp.sub hbias
  have hd := hscale.sub (hscale.mul hinverse)
  have hderiv : HasDerivAt
      (fun w => (Complex.exp (L w) - bias w) -
        (Complex.exp (L w) - bias w) * inverseLogPower K (subtractiveLogLift (L w) (bias w)))
      ((Complex.exp (L z) * L' - bias') *
        (1 - inverseLogPower K (subtractiveLogLift (L z) (bias z)) +
          (K : ℂ) * inverseLogPower K (subtractiveLogLift (L z) (bias z)) /
            subtractiveLogLift (L z) (bias z))) z := by
    apply hd.congr_deriv
    dsimp only [Pi.sub_apply]
    change _ - (_ * inverseLogPower K _ + _ * (inverseLogPower K _ * _)) = _
    field_simp [hM, hS]
    ring
  apply hderiv.congr_of_eventuallyEq
  exact Eventually.of_forall fun w => by
    simp only [scalePowerBarrier, inverseLogPower, neg_mul, Complex.exp_neg, div_eq_mul_inv]

end Hilbert16.PackageProofs.HolomorphicProxies
