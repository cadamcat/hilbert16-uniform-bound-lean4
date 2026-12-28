import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeRooms
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Facts on the room fraction of the slow core
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. (1) `0 < additiveAChargeFraction D` (`additiveAChargeRooms_spec.1`,
`Pending/ChargeRooms.lean`) and the divisor is a positive power (`additiveAChargeRadius_pos`,
`ChargeParts.lean`): `div_pos`, `pow_pos`. (2) `1 ≤ 8 * additiveAChargeRadius d`
(`additiveAChargeRadius d = 16 d + 32 ≥ 32`), so the divisor is `≥ 1` (`one_le_pow₀`) and
`div_le_self` with the fraction nonnegative. (3) `rfl`: `additiveARoomData S` has `slow := S.slow`
(`Blueprint/Elimination/AdditiveLinearization.lean:234`) and both sides are
`∏ j, (S.slow.exponent j).den` (`additiveASlowDenominator`, `ChargeParts.lean:36`). -/
/-- The room fraction of the slow core is positive, below the fraction of the charge
description, and its denominator is the slow denominator of the model. -/
theorem additiveAChargeCoreFraction_spec :
    (∀ D, 0 < additiveAChargeCoreFraction D) ∧
      (∀ D, additiveAChargeCoreFraction D ≤ additiveAChargeFraction D) ∧
      (∀ S : AdditiveASpec,
        additiveARoomDenominator (additiveARoomData S) = additiveASlowDenominator S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    unfold additiveAChargeCoreFraction
    have hr : 0 < 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
      have := additiveAChargeRadius_pos (additiveARoomDenominator D)
      linarith
    exact div_pos (additiveAChargeRooms_spec.1 D) (pow_pos hr _)
  · intro D
    unfold additiveAChargeCoreFraction
    have hr : 1 ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
      have hd : (0 : ℝ) ≤ (additiveARoomDenominator D : ℝ) := Nat.cast_nonneg _
      unfold additiveAChargeRadius
      linarith
    have hfrac : 0 ≤ additiveAChargeFraction D := (additiveAChargeRooms_spec.1 D).le
    exact div_le_self hfrac (one_le_pow₀ hr)
  · intro S
    rfl

end Hilbert16.AdditiveA
