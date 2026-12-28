import Hilbert16.CleanRoom.Calculus.PreparedDiskRescale
import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
/-! # Prepared disks of explicit free logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- The logarithm of the last free node and every explicit uncapped
increment vary by just the exponential of the real displacement.
Source: `02-flags.tex:289–304,449–467,508–529`. -/
theorem explicitFreeIncrement_bound_on_disk (center : ℂ) {x r : ℝ}
    (xNonnegative : 0 ≤ x) (radius : r ≤ 1) :
    AnalyticOnNhd ℂ (fun w => (x : ℂ) * Complex.exp (w - center)) (closedBall center r) ∧
      ∀ w ∈ closedBall center r, ‖(x : ℂ) * Complex.exp (w - center)‖ ≤ Real.exp 1 * x := by
  refine ⟨fun w _ => analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).cexp'), ?_⟩
  intro w hit
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg xNonnegative, mul_comm x]
  have distance := mem_closedBall.mp hit
  rw [dist_eq_norm] at distance
  have h := (le_abs_self (w - center).re).trans ((Complex.abs_re_le_norm _).trans (distance.trans radius))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) xNonnegative

/-- A free node continued by an uncapped increment has the same disk
order as its successor. Source: `02-flags.tex:295–304,426–429,508–529`. -/
theorem preparedLogDisk_add_uncapped {g : ℂ → ℂ} {center : ℂ} {f x C : ℝ}
    (positive : 1 ≤ f) (xNonnegative : 0 ≤ x) (constant : Real.exp 1 ≤ C) (power : ℕ)
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f) :
    let E := closedBall center (1 / (1 + Real.log (f + x)) ^ power)
    AnalyticOnNhd ℂ (fun w => g w + (x : ℂ) * Complex.exp (w - center)) E ∧
      ∀ w ∈ E, ‖g w + (x : ℂ) * Complex.exp (w - center)‖ ≤ C * (f + x) := by
  intro E
  have compare : f ≤ f + x := le_add_of_nonneg_right xNonnegative
  have fit : E ⊆ closedBall center (1 / (1 + Real.log f) ^ power) :=
    preparedLogDisk_mono center positive compare le_rfl
  have radius : 1 / (1 + Real.log (f + x)) ^ power ≤ 1 := by
    apply (div_le_one (by have := Real.log_nonneg (positive.trans compare); positivity)).mpr
    exact one_le_pow₀ (by linarith only [Real.log_nonneg (positive.trans compare)])
  obtain ⟨exponential, growth⟩ := explicitFreeIncrement_bound_on_disk center xNonnegative radius
  refine ⟨fun w hit => (analytic w (fit hit)).add (exponential w hit), fun w hit => ?_⟩
  calc
    _ ≤ ‖g w‖ + ‖(x : ℂ) * Complex.exp (w - center)‖ := norm_add_le _ _
    _ ≤ C * f + C * x := add_le_add (bound w (fit hit))
      ((growth w hit).trans (mul_le_mul_of_nonneg_right constant xNonnegative))
    _ = _ := (mul_add _ _ _).symm

/-- The boundary rule uses one finite exponential tower and the same
uncapped increment. The radius is chosen from the entire free
logarithm, including the increment. Source:
`02-flags.tex:327–336,449–467,508–529`. -/
theorem preparedLogDisk_freeBoundaryTower {L : ℂ → ℂ} {center : ℂ} {f x C : ℝ}
    (fLarge : 1 ≤ f) (constant : Real.exp 1 ≤ C) (cutoff : 2 * (1 + C ^ 2) ≤ 1 + f)
    (xNonnegative : 0 ≤ x) (base depth : ℕ) (centerValue : L center = (f : ℂ))
    (analytic : AnalyticOnNhd ℂ L (closedBall center (1 / (1 + Real.log f) ^ base)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ base), ‖L w‖ ≤ C * f) :
    let Y := (Real.exp^[depth]) (Real.exp f ^ 2)
    let T := fun w => ((Complex.exp^[depth]) (Complex.exp (L w) ^ 2)) ^ 2 +
      (x : ℂ) * Complex.exp (w - center)
    let E := closedBall center (1 / (1 + Real.log (Y ^ 2 + x)) ^ (base + 2 + 2 * depth))
    AnalyticOnNhd ℂ T E ∧ ∀ w ∈ E, ‖T w‖ ≤ (C ^ 2) ^ 2 * (Y ^ 2 + x) := by
  intro Y T E
  have COne : 1 ≤ C := (Real.one_le_exp zero_le_one).trans constant
  have CPositive := zero_lt_one.trans_le COne
  have sq : C ≤ C ^ 2 := by
    nlinarith only [mul_nonneg CPositive.le (sub_nonneg.mpr COne)]
  have C2 := constant.trans sq
  have C4 : Real.exp 1 ≤ (C ^ 2) ^ 2 := by
    have C2One := COne.trans sq
    exact C2.trans (by nlinarith only [mul_nonneg (zero_le_one.trans C2One) (sub_nonneg.mpr C2One)])
  have cutFirst : 2 * (1 + C) ≤ 1 + f := by linarith only [sq, cutoff]
  obtain ⟨expAnalytic, expBound⟩ := preparedLogDisk_exp fLarge constant cutFirst base centerValue analytic bound
  have expOne : 1 ≤ Real.exp f := Real.one_le_exp (zero_le_one.trans fLarge)
  obtain ⟨sqAnalytic, sqBound⟩ := preparedLogDisk_sq expOne CPositive.le (base + 2) expAnalytic expBound
  have squareLarge : 1 ≤ Real.exp f ^ 2 := one_le_pow₀ expOne
  have expGrow : f ≤ Real.exp f := by linarith only [Real.add_one_le_exp f]
  have fToSquare : f ≤ Real.exp f ^ 2 := expGrow.trans (by
    nlinarith only [mul_nonneg (Real.exp_pos f).le (sub_nonneg.mpr expOne)])
  have cutTower : 2 * (1 + C ^ 2) ≤ 1 + Real.exp f ^ 2 := cutoff.trans (add_le_add le_rfl fToSquare)
  have centerTower : Complex.exp (L center) ^ 2 = (Real.exp f ^ 2 : ℝ) := by
    rw [centerValue, Complex.ofReal_pow, Complex.ofReal_exp]
  obtain ⟨_, height, towerAnalytic, towerBound⟩ := preparedLogDisk_exp_iterate squareLarge C2 cutTower
    (base + 2) depth centerTower sqAnalytic sqBound
  have towerOne : 1 ≤ Y := squareLarge.trans height
  obtain ⟨lastAnalytic, lastBound⟩ :=
    preparedLogDisk_sq towerOne (sq_nonneg C) (base + 2 + 2 * depth) towerAnalytic towerBound
  exact preparedLogDisk_add_uncapped (one_le_pow₀ towerOne) xNonnegative C4 _ lastAnalytic lastBound

#print axioms explicitFreeIncrement_bound_on_disk
#print axioms preparedLogDisk_add_uncapped
#print axioms preparedLogDisk_freeBoundaryTower

end Hilbert16.CleanRoom
