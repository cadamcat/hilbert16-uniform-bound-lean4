import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:3–65,349–358`.

Split on damped. Damped_rates makes all slopes zero and all intercepts positive; fast_rates gives the designated bound independently of slopeLimit. Undamped use hzero, zero_limit_rates, and fast_rates at zero. A zero intercept in the damped branch is impossible. Constants: retain S.fastLower, not half of it; genuine slow intercepts may vanish in the undamped case. -/
theorem mixedSmall_rateData (S : MixedSpec) (hzero : S.damped = false → S.slopeLimit = 0) :
    MixedSmallRateData S := by
  cases hd : S.damped with
  | false =>
      have hlim : S.slopeLimit = 0 := hzero hd
      obtain ⟨hleft, hright⟩ := S.zero_limit_rates hd hlim
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        exact_mod_cast (hleft j).1
      · intro j
        exact_mod_cast (hright j).1
      · exact fun j hz => (hleft j).2 hz
      · exact fun j hz => (hright j).2 hz
      · intro j hj
        simpa [MixedRateList.rate, hlim] using S.fast_rates.1 j hj
      · intro j hj
        simpa [MixedRateList.rate, hlim] using S.fast_rates.2 j hj
  | true =>
      obtain ⟨hleft, hright⟩ := S.damped_rates hd
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        exact_mod_cast (le_of_lt (hleft j).2.1)
      · intro j
        exact_mod_cast (le_of_lt (hright j).2.1)
      · intro j hz
        exfalso
        exact (ne_of_gt (hleft j).2.1) hz
      · intro j hz
        exfalso
        exact (ne_of_gt (hright j).2.1) hz
      · intro j hj
        calc
          S.fastLower ≤ S.left.rate S.slopeLimit j := S.fast_rates.1 j hj
          _ = (S.left.intercept j : ℝ) := by
            simp [MixedRateList.rate, (hleft j).1]
      · intro j hj
        calc
          S.fastLower ≤ S.right.rate S.slopeLimit j := S.fast_rates.2 j hj
          _ = (S.right.intercept j : ℝ) := by
            simp [MixedRateList.rate, (hright j).1]

end Hilbert16.MixedLayers
