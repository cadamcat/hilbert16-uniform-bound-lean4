import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:691–705`.

Injectivity follows by cancelling the positive denominator and integer shift. For a grid numerator z, the lower bound gives z>=-D*Kneg*ν, while the natural ceiling M is >=D*Kneg*ν. Thus z+M>=0. Set m=(z+M).toNat, recover its exact integer value, and simplify the rational equality. Constants: M=ceil(D*Kneg*ν), division in Q, and subtraction in Z; no natural subtraction inside a cast. -/
theorem mixedSmall_slopeIndex_spec (S : MixedSpec) (hD : 0 < mixedRateDenominator S) (ν : ℝ) :
    Function.Injective (mixedSmallSlopeIndex S ν) ∧ ∀ B : ℚ,
      (∃ z : ℤ, B = (z : ℚ) / (mixedRateDenominator S : ℚ)) →
      -(mixedNegativeSlopeConstant S * ν) ≤ (B : ℝ) →
      ∃ m : ℕ, B = mixedSmallSlopeIndex S ν m := by
  have hDpos : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by exact_mod_cast hD
  have hDne : ((mixedRateDenominator S : ℚ)) ≠ 0 := by
    have hpos : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by exact_mod_cast hD
    exact ne_of_gt hpos
  constructor
  · intro m m' hm
    simp only [mixedSmallSlopeIndex] at hm
    have hnum : (((m : ℤ) - (mixedSmallSlopeShift S ν : ℤ) : ℤ) : ℚ) =
        (((m' : ℤ) - (mixedSmallSlopeShift S ν : ℤ) : ℤ) : ℚ) := by
      have := (div_eq_div_iff hDne hDne).mp hm
      exact mul_right_cancel₀ hDne this
    have hint : (m : ℤ) - (mixedSmallSlopeShift S ν : ℤ) =
        (m' : ℤ) - (mixedSmallSlopeShift S ν : ℤ) := Int.cast_injective hnum
    omega
  · intro B hB hlow
    obtain ⟨z, rfl⟩ := hB
    have hz : (mixedRateDenominator S : ℝ) * (-(mixedNegativeSlopeConstant S * ν)) ≤ (z : ℝ) := by
      have h1 : -(mixedNegativeSlopeConstant S * ν) ≤
          (z : ℝ) / (mixedRateDenominator S : ℝ) := by
        have hc := hlow
        push_cast at hc
        exact hc
      have h2 := mul_le_mul_of_nonneg_left h1 hDpos.le
      rwa [mul_div_cancel₀ _ hDpos.ne'] at h2
    have hshift : (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν ≤
        (mixedSmallSlopeShift S ν : ℝ) := Nat.le_ceil _
    have hnonneg : (0 : ℤ) ≤ z + (mixedSmallSlopeShift S ν : ℤ) := by
      have hreal : (0 : ℝ) ≤ (z : ℝ) + (mixedSmallSlopeShift S ν : ℝ) := by linarith
      exact_mod_cast hreal
    refine ⟨(z + (mixedSmallSlopeShift S ν : ℤ)).toNat, ?_⟩
    have htoNat : (((z + (mixedSmallSlopeShift S ν : ℤ)).toNat : ℤ)) =
        z + (mixedSmallSlopeShift S ν : ℤ) := Int.toNat_of_nonneg hnonneg
    have hsub : ((((z + (mixedSmallSlopeShift S ν : ℤ)).toNat : ℤ) -
        (mixedSmallSlopeShift S ν : ℤ) : ℤ)) = z := by
      rw [htoNat]
      ring
    have hsubq : (((((z + (mixedSmallSlopeShift S ν : ℤ)).toNat : ℤ) -
        (mixedSmallSlopeShift S ν : ℤ) : ℤ)) : ℚ) = (z : ℚ) := by
      rw [hsub]
    show (z : ℚ) / (mixedRateDenominator S : ℚ) =
      (((((z + (mixedSmallSlopeShift S ν : ℤ)).toNat : ℤ) -
        (mixedSmallSlopeShift S ν : ℤ) : ℤ)) : ℚ) / (mixedRateDenominator S : ℚ)
    rw [hsubq]

end Hilbert16.MixedLayers
