import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The outer formal arguments at zero profile ratio -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- At `ζ 0 = 0` the outer formal arguments have zero negative profiles and zero clock correction.
Proof sketch: `Fin.addCases` on the profile slot `i : Fin (S.slow.count + 1)` (`additiveSlowWeight = Fin.append exponent (-1)`,
`Fin.append_left`, `Fin.append_right`): a slow slot `j` with `exponent j < 0` carries `ζ 0 ^ outerNegativePower S j` with
`outerNegativePower S j ≥ 1` (`-(e_j) · d` is a positive integer since `d` is a multiple of the denominator of `e_j`,
`additiveASlowDenominator`; `Rat.num_pos`, `Int.toNat`), so it is `0`; the correction slot is `y.1 * 0 ^ d / U' = 0`
(`additiveASlowDenominator_pos`). Source: `06-additive.tex:1079–1089`. -/
theorem outerArguments_zero {S : AdditiveASpec} (ζ : Fin 5 → ℂ) (hζ : ζ 0 = 0)
    (y : AdditiveABoundedPoint S) (i : Fin (S.slow.count + 1))
    (hi : additiveSlowWeight S.slow i < 0) :
    outerArguments S ζ y (Fin.castAdd S.ordinaryDimension i) = 0 := by
  unfold outerArguments
  rw [Fin.append_left]
  revert hi
  refine Fin.addCases (m := S.slow.count) (n := 1) (fun j hj => ?_) (fun k _ => ?_) i
  · rw [Fin.append_left]
    have hneg : S.slow.exponent j < 0 := by
      simpa [additiveSlowWeight, Fin.append_left] using hj
    have hpos : 0 < -(S.slow.exponent j) * (additiveASlowDenominator S : ℚ) :=
      mul_pos (neg_pos.mpr hneg) (Nat.cast_pos.mpr (additiveASlowDenominator_pos S))
    have hnum : 0 < (-(S.slow.exponent j) * (additiveASlowDenominator S : ℚ)).num :=
      Rat.num_pos.mpr hpos
    have hpow : outerNegativePower S j ≠ 0 := by
      unfold outerNegativePower
      intro h
      rw [Int.toNat_eq_zero] at h
      exact absurd h (not_le.mpr hnum)
    simp [hneg, hζ, zero_pow hpow]
  · rw [Fin.append_right]
    simp [hζ, zero_pow (additiveASlowDenominator_pos S).ne']

end Hilbert16.AdditiveA
