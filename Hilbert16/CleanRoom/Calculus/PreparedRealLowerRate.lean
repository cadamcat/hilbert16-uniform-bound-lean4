import Hilbert16.CleanRoom.Calculus.PreparedFreeRealRate
/-! # Lower real rates from the separated values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- A sufficiently fast leading child pays half the separated
logarithm or gap in its derivative. The quarter lower bound allows
the small intervening free contribution in a saturated block.
Source: `02-flags.tex:419–424,470–505`. -/
theorem leadingValue_half_le_speed {a f speed value rate : ℝ} (aPositive : 0 < a)
    (speedLarge : 3 ≤ speed) (valueUpper : value ≤ 3 * a * Real.exp f / 2)
    (rateLower : a * (Real.exp f * speed) / 4 ≤ rate) :
    value / 2 ≤ rate := by
  have large := mul_le_mul_of_nonneg_right speedLarge (show 0 ≤ a * Real.exp f / 4 by positivity)
  linarith only [large, valueUpper, rateLower]

/-- At a free boundary the free tower and the uncapped additive
offset pay the value of the logarithmic gap in its derivative.
Source: `02-flags.tex:327–336,449–467,501–507`. -/
theorem freeBoundary_gap_le_rate {Y W x f s : ℝ} (yOne : 1 ≤ Y)
    (height : Y ≤ W) (valueNonnegative : 0 ≤ f) (nextSpeed : s ≤ W) :
    Y ^ 2 + x - f ≤ 2 * Y * W + x - s := by
  have yNonnegative := zero_le_one.trans yOne
  have wNonnegative := yNonnegative.trans height
  have enough := mul_le_mul_of_nonneg_left height yNonnegative
  have rate := mul_le_mul_of_nonneg_right yOne wNonnegative
  nlinarith only [enough, rate, nextSpeed, valueNonnegative]

#print axioms leadingValue_half_le_speed
#print axioms freeBoundary_gap_le_rate

end Hilbert16.CleanRoom
