import Hilbert16.MixedLayers.Pending.SmallResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
/-!
# Exact costs and the slope groups of a collision cluster
-/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exactCost_eq_main_add_detuning {r : ℕ} (cost : MixedCostList r) (c₀ : ℝ)
    (L H : ℂ) (hL : L ≠ 0) (j : Fin (r + 1)) :
    mixedExactCosts cost L ((c₀ : ℂ) * L + H) j =
      (mixedMainCost cost c₀ j : ℂ) + ((cost j).2 : ℂ) * (H / L) := by
  unfold mixedExactCosts mixedMainCost
  push_cast
  field_simp [hL]
  <;> ring

theorem exactCost_ne_of_outside_cluster {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ)
    (L H : ℂ) (hdom : (L, H) ∈ mixedClusterDomain cost c₀ ν R)
    (j j' : Fin (r + 1)) (hj : j ∈ mixedCollisionCluster cost c₀ ν)
    (hj' : j' ∉ mixedCollisionCluster cost c₀ ν) :
    mixedExactCosts cost L ((c₀ : ℂ) * L + H) j' ≠
      mixedExactCosts cost L ((c₀ : ℂ) * L + H) j := by
  have hνj : mixedMainCost cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  have hνj' : mixedMainCost cost c₀ j' ≠ ν := by simpa [mixedCollisionCluster] using hj'
  have hin : ‖((cost j).2 : ℂ) * H‖ < R := by simpa [hνj] using hdom.2.2 j
  have hout : R < ‖((mixedMainCost cost c₀ j' - ν : ℝ) : ℂ) * L + ((cost j').2 : ℂ) * H‖ := by
    simpa [hνj'] using hdom.2.2 j'
  intro heq
  have hshift (i : Fin (r + 1)) :
      (mixedExactCosts cost L ((c₀ : ℂ) * L + H) i - (ν : ℂ)) * L =
        ((mixedMainCost cost c₀ i - ν : ℝ) : ℂ) * L + ((cost i).2 : ℂ) * H := by
    rw [exactCost_eq_main_add_detuning cost c₀ L H hdom.1 i]
    push_cast
    field_simp [hdom.1]
    <;> ring
  have heq' := congrArg (fun z : ℂ => (z - (ν : ℂ)) * L) heq
  rw [hshift j', hshift j, hνj, sub_self, Complex.ofReal_zero, zero_mul, zero_add] at heq'
  rw [heq'] at hout
  exact (not_lt_of_ge hin.le) hout

theorem poleRoom_of_clusterDomain {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ)
    (L H : ℂ) (hdom : (L, H) ∈ mixedClusterDomain cost c₀ ν R)
    (j : Fin (r + 1)) (hj : j ∈ mixedCollisionCluster cost c₀ ν) :
    H / L ∈ mixedSmallPoleRoom cost c₀ ν (cost j).2 := by
  have hνj : mixedMainCost cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  intro j' hj' hz
  have hdiff :
      mixedExactCosts cost L ((c₀ : ℂ) * L + H) j' -
        mixedExactCosts cost L ((c₀ : ℂ) * L + H) j =
      ((mixedMainCost cost c₀ j' - ν : ℝ) : ℂ) +
        (((cost j').2 - (cost j).2 : ℚ) : ℂ) * (H / L) := by
    rw [exactCost_eq_main_add_detuning cost c₀ L H hdom.1 j',
      exactCost_eq_main_add_detuning cost c₀ L H hdom.1 j, hνj]
    push_cast
    ring
  exact exactCost_ne_of_outside_cluster cost c₀ ν R L H hdom j j' hj hj'
    (sub_eq_zero.mp (hdiff.trans hz))

theorem exactCosts_residue_eq_retained {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ)
    (L H : ℂ) (hH : H ≠ 0) (hdom : (L, H) ∈ mixedClusterDomain cost c₀ ν R)
    (j : Fin (r + 1)) (hj : j ∈ mixedCollisionCluster cost c₀ ν) :
    convolutionResiduePolynomial (mixedExactCosts cost L ((c₀ : ℂ) * L + H))
        (mixedExactCosts cost L ((c₀ : ℂ) * L + H) j) L =
      ∑ l ∈ Finset.range (mixedSlopeGroup cost c₀ ν (cost j).2).card,
        L ^ l * mixedSmallRetainedCoefficient cost c₀ ν (cost j).2 l (H / L) := by
  classical
  have ha : mixedExactCosts cost L ((c₀ : ℂ) * L + H) =
      fun i => (mixedMainCost cost c₀ i : ℂ) + ((cost i).2 : ℂ) * (H / L) := by
    funext i
    exact exactCost_eq_main_add_detuning cost c₀ L H hdom.1 i
  have hνj : mixedMainCost cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  rw [ha]
  dsimp only
  rw [hνj]
  exact mixedSmallRetainedCoefficient_residue cost c₀ ν (cost j).2 (H / L) L
    (div_ne_zero hH hdom.1) (poleRoom_of_clusterDomain cost c₀ ν R L H hdom j hj)
    ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩

end Hilbert16.MixedLayers.MixedSepExpansion
