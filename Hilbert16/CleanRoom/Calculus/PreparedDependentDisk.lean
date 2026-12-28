import Hilbert16.CleanRoom.Calculus.PreparedLogDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskVariation
/-! # The common disk for a dependent logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- At a positive leading exponential, the later logarithm varies by
at most one on a disk whose radius is reciprocal polylogarithmic in
the new row or gap. Source: `02-flags.tex:409–424,508–518`. -/
theorem norm_laterLog_displacement_of_leadingValue {g : ℂ → ℂ} {center z : ℂ} {a C f value : ℝ}
    (aPositive : 0 < a) (Cnonnegative : 0 ≤ C) (fLarge : 1 ≤ f) (valueLarge : 1 ≤ value) (power : ℕ)
    (leading : a * Real.exp f / 4 ≤ value)
    (cutoff : 2 * (1 + C) * (1 + |Real.log (a / 4)|) ^ (power + 1) ≤ 1 + Real.log value)
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f)
    (inside : z ∈ closedBall center (1 / (1 + Real.log value) ^ (power + 2))) :
    ‖g z - g center‖ ≤ 1 := by
  let L := 1 + Real.log value
  let Q := 1 + |Real.log (a / 4)|
  let Ρ := 1 + Real.log f
  have Lone : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg valueLarge]
  have Qone : 1 ≤ Q := by dsimp only [Q]; linarith only [abs_nonneg (Real.log (a / 4))]
  have Ρone : 1 ≤ Ρ := by dsimp only [Ρ]; linarith only [Real.log_nonneg fLarge]
  have fPositive := zero_lt_one.trans_le fLarge
  have Lpositive := zero_lt_one.trans_le Lone
  have Ρpositive := zero_lt_one.trans_le Ρone
  have coefficient : 0 < a / 4 := by positivity
  have logLeading := Real.log_le_log (mul_pos coefficient (Real.exp_pos f))
    (show a / 4 * Real.exp f ≤ value by linarith only [leading])
  rw [Real.log_mul coefficient.ne' (Real.exp_pos f).ne', Real.log_exp] at logLeading
  have fBound : f ≤ Q * L := by
    have := mul_nonneg (abs_nonneg (Real.log (a / 4))) (Real.log_nonneg valueLarge)
    dsimp only [Q, L]
    nlinarith only [this, logLeading, neg_abs_le (Real.log (a / 4))]
  have Ρle : Ρ ≤ f := by dsimp only [Ρ]; linarith only [Real.log_le_sub_one_of_pos fPositive]
  have first : f * Ρ ^ power ≤ (Q * L) ^ (power + 1) := by
    rw [pow_succ]
    have powers := pow_le_pow_left₀ Ρpositive.le (Ρle.trans fBound) power
    exact (mul_le_mul fBound powers (pow_nonneg Ρpositive.le _) (by positivity)).trans_eq (mul_comm _ _)
  have cost : 2 * (1 + C) * f * Ρ ^ power ≤ L ^ (power + 2) := calc
    _ = (2 * (1 + C)) * (f * Ρ ^ power) := mul_assoc _ _ _
    _ ≤ (2 * (1 + C)) * (Q * L) ^ (power + 1) :=
      mul_le_mul_of_nonneg_left first (by positivity)
    _ = (2 * (1 + C) * Q ^ (power + 1)) * L ^ (power + 1) := by rw [mul_pow]; ring
    _ ≤ L * L ^ (power + 1) := mul_le_mul_of_nonneg_right cutoff (pow_nonneg Lpositive.le _)
    _ = _ := by rw [show power + 2 = power + 1 + 1 by omega, pow_succ]; ring
  have radiusCost : 2 * Ρ ^ power ≤ L ^ (power + 2) := by
    have baseline : 1 ≤ (1 + C) * f := by nlinarith only [Cnonnegative, fLarge, mul_nonneg Cnonnegative fPositive.le]
    have pay := mul_le_mul_of_nonneg_right baseline (show 0 ≤ 2 * Ρ ^ power by positivity)
    linarith only [pay, cost]
  have radius : 1 / L ^ (power + 2) ≤ (1 / Ρ ^ power / 2) := by
    calc
      _ ≤ 1 / (2 * Ρ ^ power) := one_div_le_one_div_of_le (by positivity) radiusCost
      _ = _ := by field_simp [Ρpositive.ne'] <;> ring
  have near : z ∈ closedBall center (1 / Ρ ^ power / 2) :=
    mem_closedBall.mpr ((mem_closedBall.mp inside).trans radius)
  have displacement := norm_log_displacement_of_closedBall (show 0 < 1 / Ρ ^ power by positivity)
    analytic bound near
  have derivativeCost : 2 * C * f * Ρ ^ power ≤ L ^ (power + 2) := by
    have nonnegative : 0 ≤ 2 * f * Ρ ^ power := by positivity
    have pay := mul_le_mul_of_nonneg_right (show C ≤ 1 + C by linarith) nonnegative
    linarith only [pay, cost]
  refine displacement.trans ?_
  have normBound : ‖z - center‖ ≤ 1 / L ^ (power + 2) :=
    by simpa only [Metric.mem_closedBall, dist_eq_norm] using inside
  calc
    _ ≤ (C * f / (1 / Ρ ^ power / 2)) * (1 / L ^ (power + 2)) :=
      mul_le_mul_of_nonneg_left normBound (by positivity)
    _ = (2 * C * f * Ρ ^ power) / L ^ (power + 2) := by
      field_simp [Ρpositive.ne'] <;> ring
    _ ≤ 1 := (div_le_one (pow_pos Lpositive _)).mpr derivativeCost

#print axioms norm_laterLog_displacement_of_leadingValue

end Hilbert16.CleanRoom
