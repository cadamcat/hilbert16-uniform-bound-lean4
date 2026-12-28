import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedGoodGapControl
/-! # A common modulus for the contour's real gap ratios -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- After a numerical gap floor the exponentially weighted contour
ratio is bounded by the square root of any bound for the real scale
ratio. Source: `02-flags.tex:636–657,659–697`. -/
theorem preparedGapRatio_le_sqrt_error {C : ℝ} (Cnonnegative : 0 ≤ C) (power : ℕ) :
    ∃ floor : ℝ, ∀ g e : ℝ, floor ≤ g → Real.exp (-g) ≤ e →
      2 * Real.exp (-g) * (1 + 4 * C * g * (1 + Real.log g) ^ power) ≤ Real.sqrt e := by
  let p := power + 1
  have small : Tendsto (fun u : ℝ =>
      2 * Real.exp (-u) + (8 * C * 2 ^ p) * (u ^ p * Real.exp (-u))) atTop (𝓝 0) := by
    have zero := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2
    have later := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).const_mul (8 * C * 2 ^ p)
    simpa only [pow_zero, one_mul, mul_zero, add_zero] using zero.add later
  obtain ⟨floor₀, above⟩ := eventually_atTop.mp (small.eventually (Iio_mem_nhds one_pos))
  let floor := 2 * max 1 floor₀
  refine ⟨floor, fun g e late error => ?_⟩
  have gOne : 1 ≤ g := by
    have one := le_max_left (1 : ℝ) floor₀
    dsimp only [floor] at late
    linarith only [one, late]
  have gPos := zero_lt_one.trans_le gOne
  have atHalf : floor₀ ≤ g / 2 := by
    have one := le_max_right (1 : ℝ) floor₀
    dsimp only [floor] at late
    linarith only [one, late]
  have weight : (1 + Real.log g) ^ power ≤ g ^ power :=
    pow_le_pow_left₀ (by linarith only [Real.log_nonneg gOne])
      (by linarith only [Real.log_le_sub_one_of_pos gPos]) _
  have half := above (g / 2) atHalf
  change 2 * Real.exp (-(g / 2)) + (8 * C * 2 ^ p) * ((g / 2) ^ p * Real.exp (-(g / 2))) < 1 at half
  have factor : 2 ^ p * (g / 2) ^ p = g ^ p := by
    rw [← mul_pow, show 2 * (g / 2) = g by ring]
  have cap : 2 * Real.exp (-(g / 2)) * (1 + 4 * C * g * (1 + Real.log g) ^ power) ≤ 1 := by
    have poly := mul_le_mul_of_nonneg_left weight
      (show 0 ≤ 2 * Real.exp (-(g / 2)) * (4 * C * g) by positivity)
    have expWeight :
        (8 * C * 2 ^ p) * ((g / 2) ^ p * Real.exp (-(g / 2))) =
          8 * C * g ^ (power + 1) * Real.exp (-(g / 2)) := by
      calc
        _ = 8 * C * (2 ^ p * (g / 2) ^ p) * Real.exp (-(g / 2)) := by ring
        _ = _ := by rw [factor]
    rw [expWeight, pow_succ] at half
    linarith only [poly, half.le]
  have budget := mul_le_mul_of_nonneg_right cap (Real.exp_pos (-(g / 2))).le
  have squared : Real.exp (-(g / 2)) * Real.exp (-(g / 2)) = Real.exp (-g) := by
    rw [← Real.exp_add, show -(g / 2) + -(g / 2) = -g by ring]
  have root : Real.exp (-(g / 2)) ≤ Real.sqrt e := by
    have sqrtBound := Real.sqrt_le_sqrt error
    rwa [← squared, ← pow_two, Real.sqrt_sq (Real.exp_pos _).le] at sqrtBound
  have paid := budget.trans_eq (one_mul _)
  calc
    _ = (2 * Real.exp (-(g / 2)) * (1 + 4 * C * g * (1 + Real.log g) ^ power)) *
        Real.exp (-(g / 2)) := by
      rw [← squared]
      ring
    _ ≤ _ := paid.trans root

/-- Taking a square root preserves a common vanishing modulus.
Source: `02-flags.tex:636–657`; `04-calculus.tex:46–77`. -/
def VanishingModulus.sqrt (E : VanishingModulus) : VanishingModulus where
  value := fun u => Real.sqrt (E.value u)
  nonnegative := fun u => Real.sqrt_nonneg _
  tends_zero := by
    have continuous : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt
    rw [Real.sqrt_zero] at continuous
    exact continuous.comp E.tends_zero

#print axioms preparedGapRatio_le_sqrt_error
#print axioms VanishingModulus.sqrt

end Hilbert16.CleanRoom
