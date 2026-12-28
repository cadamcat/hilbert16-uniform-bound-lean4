import Hilbert16.CleanRoom.Calculus.PreparedCapCorrectionDisk
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapDisk
/-! # Finite jets of the actual small capped gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- Each complex derivative of the explicit uncapped increment is
the increment itself. Source: `02-flags.tex:295–304,426–429`. -/
theorem iteratedDeriv_explicitFreeIncrement (x : ℝ) (center : ℂ) (order : ℕ) :
    iteratedDeriv order (fun w : ℂ => (x : ℂ) * Complex.exp (w - center)) =
      (fun w : ℂ => (x : ℂ) * Complex.exp (w - center)) := by
  induction order with
  | zero => rw [iteratedDeriv_zero]
  | succ order ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    have d := (((hasDerivAt_id w).sub_const center).cexp).const_mul (x : ℂ)
    simpa only [id_eq, mul_one, one_mul] using d.deriv

/-- The actual cap has an order-uniform bound in the small-ratio
regime once the chosen order's scalar exponential expense is paid.
The proof estimates only the cap correction by Cauchy's inequality.
Source: `02-flags.tex:426–447,519–552`. -/
theorem preparedCapSmall_norm_jet {L : ℂ → ℂ} {center z : ℂ} {f x y C : ℝ}
    (fLarge : 2 ≤ f) (Cnonnegative : 0 ≤ C) (cutoff : 16 * (1 + C) ≤ 1 + Real.log f)
    (xNonnegative : 0 ≤ x) (smallX : x ≤ Real.exp (f / 2)) (largeY : Real.exp (3 * f / 4) ≤ y)
    (power order : ℕ)
    (analytic : AnalyticOnNhd ℂ L (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖L w‖ ≤ C * f)
    (inside : z ∈ closedBall center (1 / (1 + Real.log f) ^ (power + 1) / 2))
    (pays : (order.factorial : ℝ) * (Real.exp 1 * 2 ^ order) *
      (1 + Real.log f) ^ ((power + 1) * order) * Real.exp (-(f / 16)) ≤ 1) :
    let X := fun w => (x : ℂ) * Complex.exp (w - center)
    let Y := fun w => (y : ℂ) * Complex.exp (L w - L center)
    ‖iteratedDeriv order (fun w => Y w * (1 - Complex.exp (-(X w / Y w)))) z‖ ≤
      (2 * (1 + Real.exp 1)) * (y * (1 - Real.exp (-(x / y)))) := by
  intro X Y
  let cap := fun w => Y w * (1 - Complex.exp (-(X w / Y w)))
  let correction := fun w => cap w - X w
  have small := preparedCapCorrection_jet_of_paid_radius fLarge Cnonnegative cutoff xNonnegative
    smallX largeY power order analytic bound inside pays
  obtain ⟨xAnalytic, yAnalytic, yNonzero, xBound, _⟩ :=
    preparedCapCorrection_control_on_disk fLarge Cnonnegative cutoff xNonnegative smallX largeY power analytic bound
  let R := 1 / (1 + Real.log f) ^ (power + 1)
  have Rnonnegative : 0 ≤ R := by
    dsimp only [R]
    have := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans fLarge)
    positivity
  have hit : z ∈ closedBall center R :=
    closedBall_subset_closedBall (by linarith only [Rnonnegative]) inside
  have xLocal : AnalyticAt ℂ X z := xAnalytic z hit
  have yLocal : AnalyticAt ℂ Y z := yAnalytic z hit
  have correctionLocal : AnalyticAt ℂ correction z :=
    (yLocal.mul (analyticAt_const.sub ((xLocal.div yLocal (yNonzero z hit)).neg.cexp'))).sub xLocal
  have capEq : cap = correction + X := by
    funext w
    change cap w = cap w - X w + X w
    ring
  have explicit := congrFun (iteratedDeriv_explicitFreeIncrement x center order) z
  have yPos := (Real.exp_pos (3 * f / 4)).trans_le largeY
  have xLey := smallX.trans ((Real.exp_le_exp.mpr (by linarith only [fLarge])).trans largeY)
  have lower : x / 2 ≤ y * (1 - Real.exp (-(x / y))) := by
    simpa only [min_eq_left xLey] using min_le_twice_real_entireCap xNonnegative yPos
  change ‖iteratedDeriv order cap z‖ ≤ _
  rw [capEq, iteratedDeriv_add correctionLocal.contDiffAt xLocal.contDiffAt]
  have estimateX : ‖iteratedDeriv order X z‖ ≤ Real.exp 1 * x := by
    change ‖iteratedDeriv order (fun w : ℂ => (x : ℂ) * Complex.exp (w - center)) z‖ ≤ _
    rw [explicit]
    exact xBound z hit
  calc
    _ ≤ ‖iteratedDeriv order correction z‖ + ‖iteratedDeriv order X z‖ := norm_add_le _ _
    _ ≤ x + Real.exp 1 * x := add_le_add small estimateX
    _ ≤ _ := by
      have pay := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2 * (1 + Real.exp 1) by positivity)
      linarith only [pay]

#print axioms iteratedDeriv_explicitFreeIncrement
#print axioms preparedCapSmall_norm_jet

end Hilbert16.CleanRoom
