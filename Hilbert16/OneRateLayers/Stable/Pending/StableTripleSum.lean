import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.ReducedDefs
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Unfold `stableTripleChargeSum` and `stableChargeSum`; for each `k`, split the inner sum over
`l ∈ Finset.range (k + 1)` as `l = 0` plus `l = i + 1` (`Finset.sum_range_succ'`); the shifted terms vanish by `h`
(`Finset.sum_eq_zero`, then `mul_zero`), and the `l = 0` term is `q ^ 0 * … = …` (`pow_zero`, `one_mul`). -/
/-- A charge sum of the layer form whose coefficients with positive outside clock degree vanish is the stable charge
sum of its clock-degree-zero coefficients. -/
theorem stableTripleChargeSum_eq_of_middle {S : StableSpec}
    {c : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ} {w : StableBoundedPoint S}
    (h : ∀ k l j, 1 ≤ l → c k l j w = 0) (K J : ℕ) (q : ℂ) :
    stableTripleChargeSum c K J q w = stableChargeSum (fun k j => c k 0 j) K J q w := by
  unfold stableTripleChargeSum stableChargeSum
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  rw [Finset.sum_range_succ']
  have hzero :
      ∑ l ∈ Finset.range k, q ^ (l + 1) *
        ∑ j ∈ Finset.range J, c k (l + 1) j w * q⁻¹ ^ j = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hcoeff :
        ∑ j ∈ Finset.range J, c k (l + 1) j w * q⁻¹ ^ j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [h k (l + 1) j (by omega)]
      simp
    rw [hcoeff]
    simp
  rw [hzero]
  simp

end Hilbert16.OneRateLayers
