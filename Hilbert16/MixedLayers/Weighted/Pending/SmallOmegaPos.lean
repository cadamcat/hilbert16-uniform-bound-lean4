import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The lattice unit of the slow exponential is positive. Source: `08-mixed.tex:691–705`. -/
theorem smallOmega_pos (S : MixedSpec) : 0 < (smallOmega S : ℝ) := by
  have hden : 0 < mixedRateDenominator S := by
    unfold mixedRateDenominator
    exact Nat.mul_pos
      (Finset.prod_pos fun j _ =>
        Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
      (Finset.prod_pos fun j _ =>
        Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)
  have hdenQ : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by
    exact_mod_cast hden
  have hωQ : (0 : ℚ) < 1 / (mixedRateDenominator S : ℚ) :=
    one_div_pos.mpr hdenQ
  change 0 < ((1 / (mixedRateDenominator S : ℚ) : ℚ) : ℝ)
  exact_mod_cast hωQ

end Hilbert16.MixedLayers
