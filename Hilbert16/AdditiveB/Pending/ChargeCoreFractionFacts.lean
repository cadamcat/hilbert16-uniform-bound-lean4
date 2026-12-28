import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Facts on the room fraction of the slow core (model B)
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. (1) `additiveBChargeRoomFraction_pos` (`ChargeBaseFlow.lean:413`) and the divisor is
a positive power (`additiveBChargeRadius_pos`, `ChargeBaseFlow.lean:60`): `div_pos`, `pow_pos`.
(2) `1 ≤ 8 * additiveBChargeRadius d` (`additiveBChargeRadius d = 16 d + 32 ≥ 32`), so the divisor
is `≥ 1` (`one_le_pow₀`) and `div_le_self` with the fraction nonnegative. (3) `rfl`:
`additiveBRoomData S` has `slow, left, right, leftPower, rightPower` of `S`
(`Blueprint/Elimination/AdditiveResidual.lean:219`), and both sides are the product of the three
denominators (`additiveBDenominator`, `ChargeBaseFlow.lean:27`). -/
/-- The room fraction of the slow core is positive, below the residual charge fraction, and its
denominator is the common denominator of the model. -/
theorem additiveBChargeCoreFraction_spec :
    (∀ D, 0 < additiveBChargeCoreFraction D) ∧
      (∀ D, additiveBChargeCoreFraction D ≤ additiveBChargeRoomFraction D) ∧
      (∀ S : AdditiveBSpec,
        additiveBRoomDenominator (additiveBRoomData S) = additiveBDenominator S) := by
  refine ⟨fun D => ?_, fun D => ?_, fun S => rfl⟩
  · unfold additiveBChargeCoreFraction
    exact div_pos (additiveBChargeRoomFraction_pos D) (pow_pos (mul_pos (by norm_num)
      (additiveBChargeRadius_pos _)) _)
  · unfold additiveBChargeCoreFraction
    refine div_le_self (additiveBChargeRoomFraction_pos D).le (one_le_pow₀ ?_)
    have hd : (0 : ℝ) ≤ (additiveBRoomDenominator D : ℝ) := Nat.cast_nonneg _
    unfold additiveBChargeRadius
    linarith

end Hilbert16.AdditiveB
