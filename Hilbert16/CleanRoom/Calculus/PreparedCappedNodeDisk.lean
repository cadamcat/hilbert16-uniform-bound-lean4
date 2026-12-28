import Hilbert16.CleanRoom.Calculus.PreparedCapCorrectionDisk
import Hilbert16.CleanRoom.Calculus.PreparedCapLargeDisk
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapDisk
import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
/-! # The prepared disk of a capped free logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- The two cap estimates give a single disk bound for the actual
free logarithm after adding its successor. A small gap need not
supply an entire disk of its own radius.
Source: `02-flags.tex:305–322,426–447,519–552`. -/
theorem preparedLogDisk_add_capped {L g : ℂ → ℂ} {center : ℂ} {f next x y C : ℝ}
    (fLarge : 2 ≤ f) (nextLarge : 1 ≤ next) (Cnonnegative : 0 ≤ C)
    (xNonnegative : 0 ≤ x) (largeY : Real.exp (3 * f / 4) ≤ y)
    (power : ℕ) (rescaleFloor : (1 + Real.log 2) ^ power ≤ 1 + Real.log (f / 2))
    (smallFloor : 16 * (1 + C) ≤ 1 + Real.log f)
    (Lanalytic : AnalyticOnNhd ℂ L (closedBall center (1 / (1 + Real.log f) ^ power)))
    (Lbound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖L w‖ ≤ C * f)
    (gBound : ∀ w ∈ closedBall center (1 / (1 + Real.log next) ^ power), ‖g w‖ ≤ C * next)
    (gapLarge : 1 ≤ y * (1 - Real.exp (-(x / y))))
    (childLe : f ≤ next + y * (1 - Real.exp (-(x / y))))
    (cutoff : 2 * (1 + 8 * C) * (1 + |Real.log (1 / 2)|) ^ (power + 2) ≤
      1 + Real.log (y * (1 - Real.exp (-(x / y)))))
    (roomFloor : 4 ≤ 1 + Real.log (y * (1 - Real.exp (-(x / y))))) :
    let gap := y * (1 - Real.exp (-(x / y)))
    let E := closedBall center (1 / (1 + Real.log (next + gap)) ^ (power + 3))
    let X := fun w => (x : ℂ) * Complex.exp (w - center)
    let Y := fun w => (y : ℂ) * Complex.exp (L w - L center)
    ∀ z ∈ E, ‖g z + Y z * (1 - Complex.exp (-(X z / Y z)))‖ ≤
      max C (4 * Real.exp 1) * (next + gap) := by
  intro gap E X Y z hit
  have yPositive := (Real.exp_pos (3 * f / 4)).trans_le largeY
  have nextLe : next ≤ next + gap := le_add_of_nonneg_right (zero_le_one.trans gapLarge)
  have successor : ‖g z‖ ≤ C * next :=
    gBound z (preparedLogDisk_mono center nextLarge nextLe (by omega) hit)
  have cap : ‖Y z * (1 - Complex.exp (-(X z / Y z)))‖ ≤ 4 * Real.exp 1 * gap := by
    rcases le_or_gt x (Real.exp (f / 2)) with small | large
    · have interior : z ∈ closedBall center (1 / (1 + Real.log f) ^ (power + 1)) :=
        preparedLogDisk_mono center ((by norm_num : (1 : ℝ) ≤ 2).trans fLarge) childLe (by omega) hit
      obtain ⟨_, _, yNe, xBound, ratio⟩ :=
        preparedCapCorrection_control_on_disk fLarge Cnonnegative smallFloor xNonnegative small largeY
          power Lanalytic Lbound
      have smallRatio : ‖X z / Y z‖ ≤ 1 := (ratio z interior).trans
        (Real.exp_le_one_iff.mpr (by linarith only [fLarge]))
      have xLeY : x ≤ y := small.trans
        ((Real.exp_le_exp.mpr (by linarith only [fLarge])).trans largeY)
      have realSize : x / 2 ≤ gap := by
        simpa only [min_eq_left xLeY] using min_le_twice_real_entireCap xNonnegative yPositive
      calc
        _ ≤ 2 * min ‖X z‖ ‖Y z‖ := norm_entireCap_le_min (yNe z interior) (Or.inr smallRatio)
        _ ≤ 2 * (Real.exp 1 * x) := mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (xBound z interior)) (by norm_num)
        _ ≤ _ := by
          have compare := mul_le_mul_of_nonneg_left realSize (show 0 ≤ 4 * Real.exp 1 by positivity)
          linarith only [compare]
    · have fit : z ∈ closedBall center (1 / (1 + Real.log gap) ^ (power + 3)) :=
        preparedLogDisk_mono center gapLarge (le_add_of_nonneg_left (zero_le_one.trans nextLarge)) le_rfl hit
      exact preparedCapLarge_bound_on_disk fLarge Cnonnegative large.le largeY power rescaleFloor Lanalytic
        Lbound gapLarge cutoff roomFloor z fit
  calc
    _ ≤ ‖g z‖ + ‖Y z * (1 - Complex.exp (-(X z / Y z)))‖ := norm_add_le _ _
    _ ≤ C * next + (4 * Real.exp 1) * gap := add_le_add successor cap
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans nextLarge))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans gapLarge))

#print axioms preparedLogDisk_add_capped

end Hilbert16.CleanRoom
