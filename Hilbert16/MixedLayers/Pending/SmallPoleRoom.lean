import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

 /-- The unequal-main-charge room is open and contains ratio zero. Source: `08-mixed.tex:536–553,737–746`.

Each denominator is affine continuous, so its nonzero locus is open; take the finite intersection. At h=0 a denominator vanishes exactly when its index belongs to mixedCollisionCluster. Constants: finite original cost list; no separation of distinct B within the same main cluster is required. -/
theorem mixedSmallPoleRoom_spec {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ) :
    IsOpen (mixedSmallPoleRoom cost c₀ ν B) ∧ (0 : ℂ) ∈ mixedSmallPoleRoom cost c₀ ν B := by
  classical
  let J := Finset.univ \ mixedCollisionCluster cost c₀ ν
  have hroom : mixedSmallPoleRoom cost c₀ ν B =
      ⋂ j ∈ J, {h : ℂ |
        ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
          (((cost j).2 - B : ℚ) : ℂ) * h ≠ 0} := by
    ext h
    simp [mixedSmallPoleRoom, J]
  refine ⟨?_, ?_⟩
  · rw [hroom]
    apply isOpen_biInter_finset
    intro j hj
    apply isOpen_ne_fun
    · exact continuous_const.add (continuous_const.mul continuous_id)
    · exact continuous_const
  · change ∀ j ∉ mixedCollisionCluster cost c₀ ν,
      ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
        (((cost j).2 - B : ℚ) : ℂ) * 0 ≠ 0
    intro j hj
    rw [mul_zero, add_zero]
    have hmain : mixedMainCost cost c₀ j ≠ ν := by
      intro heq
      apply hj
      simp [mixedCollisionCluster, heq]
    exact_mod_cast (sub_ne_zero.mpr hmain)

end Hilbert16.MixedLayers
