import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.Pending.HighEstimatePieces
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.CircleResidues
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ExactCosts
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Grouped slope residues of a whole collision cluster -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exactCost_shift_norm {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (L H : ℂ) (hL : L ≠ 0) (j : Fin (r + 1)) :
    ‖-(ν : ℂ) + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j‖ =
      ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ / ‖L‖ := by
  rw [← norm_div]
  congr 1
  rw [exactCost_eq_main_add_detuning cost c₀ L H hL j]
  push_cast
  field_simp [hL]
  <;> ring

theorem exactCost_inside_iff {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ)
    (L H : ℂ) (hdom : (L, H) ∈ mixedClusterDomain cost c₀ ν R)
    (j : Fin (r + 1)) :
    ‖-(ν : ℂ) + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j‖ < R / ‖L‖ ↔
      mixedMainCost cost c₀ j = ν := by
  have hnL : 0 < ‖L‖ := norm_pos_iff.mpr hdom.1
  rw [exactCost_shift_norm cost c₀ ν L H hdom.1 j]
  by_cases hmain : mixedMainCost cost c₀ j = ν
  · have hin : ‖((cost j).2 : ℂ) * H‖ < R := by simpa [hmain] using hdom.2.2 j
    simp only [hmain, sub_self, Complex.ofReal_zero, zero_mul, zero_add]
    exact ⟨fun _ => trivial, fun _ => div_lt_div_of_pos_right hin hnL⟩
  · have hout : R < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ := by
      simpa [hmain] using hdom.2.2 j
    exact ⟨fun h => False.elim ((not_lt_of_ge (div_lt_div_of_pos_right hout hnL).le) h),
      fun h => False.elim (hmain h)⟩

theorem cluster_eq_filtered_residues {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ)
    (L H : ℂ) (hν : ν ∈ mixedMainCharges cost c₀)
    (hdom : (L, H) ∈ mixedClusterDomain cost c₀ ν R) :
    mixedClusterContribution cost c₀ ν R (L, H) =
      ∑ v ∈ convolutionCostValues (mixedExactCosts cost L ((c₀ : ℂ) * L + H)),
        if ‖-(ν : ℂ) + v‖ < R / ‖L‖ then
          Complex.exp (-v * L) *
            convolutionResiduePolynomial (mixedExactCosts cost L ((c₀ : ℂ) * L + H)) v L
        else 0 := by
  have hnL : 0 < ‖L‖ := norm_pos_iff.mpr hdom.1
  rw [mixedClusterContribution_eq_circleAt cost c₀ ν R hdom.2.1 hν L H hdom.1]
  apply circleAt_eq_filtered_residues _ L (-(ν : ℂ)) (R / ‖L‖)
    (div_nonneg hdom.2.1.le (norm_nonneg L))
  intro v hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
  by_cases hmain : mixedMainCost cost c₀ j = ν
  · exact Or.inl ((exactCost_inside_iff cost c₀ ν R L H hdom j).mpr hmain)
  · apply Or.inr
    rw [exactCost_shift_norm cost c₀ ν L H hdom.1 j]
    exact div_lt_div_of_pos_right (by simpa [hmain] using hdom.2.2 j) hnL

theorem cluster_eq_slope_residues {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ)
    (L H : ℂ) (hH : H ≠ 0) (hν : ν ∈ mixedMainCharges cost c₀)
    (hdom : (L, H) ∈ mixedClusterDomain cost c₀ ν R) :
    mixedClusterContribution cost c₀ ν R (L, H) =
      ∑ B ∈ (mixedCollisionCluster cost c₀ ν).image (fun j => (cost j).2),
        Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) *
          ∑ l ∈ Finset.range (mixedSlopeGroup cost c₀ ν B).card,
            L ^ l * mixedSmallRetainedCoefficient cost c₀ ν B l (H / L) := by
  classical
  let a := mixedExactCosts cost L ((c₀ : ℂ) * L + H)
  let J := mixedCollisionCluster cost c₀ ν
  let Bs := J.image (fun j => (cost j).2)
  let φ : ℚ → ℂ := fun B => (ν : ℂ) + (B : ℂ) * (H / L)
  have hφ : Function.Injective φ := by
    intro B B' hBB
    dsimp [φ] at hBB
    have hcast : (B : ℂ) = (B' : ℂ) :=
      mul_right_cancel₀ (div_ne_zero hH hdom.1) (add_left_cancel hBB)
    exact_mod_cast hcast
  have hvalue (j : Fin (r + 1)) (hj : j ∈ J) : φ (cost j).2 = a j := by
    have hmain : mixedMainCost cost c₀ j = ν := by simpa [J, mixedCollisionCluster] using hj
    dsimp [φ, a]
    rw [exactCost_eq_main_add_detuning cost c₀ L H hdom.1 j, hmain]
  have hset : (convolutionCostValues a).filter (fun v => ‖-(ν : ℂ) + v‖ < R / ‖L‖) =
      Bs.image φ := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv, hin⟩ := Finset.mem_filter.mp hv
      obtain ⟨j, -, hjv⟩ := Finset.mem_image.mp hv
      have hmain : mixedMainCost cost c₀ j = ν :=
        (exactCost_inside_iff cost c₀ ν R L H hdom j).mp (by simpa [← hjv] using hin)
      have hj : j ∈ J := by simp [J, mixedCollisionCluster, hmain]
      exact Finset.mem_image.mpr ⟨(cost j).2, Finset.mem_image.mpr ⟨j, hj, rfl⟩,
        (hvalue j hj).trans hjv⟩
    · intro hv
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, hj, hB⟩ := Finset.mem_image.mp hB
      rw [← hB, hvalue j hj]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
      apply (exactCost_inside_iff cost c₀ ν R L H hdom j).mpr
      simpa [J, mixedCollisionCluster] using hj
  rw [cluster_eq_filtered_residues cost c₀ ν R L H hν hdom, ← Finset.sum_filter]
  change (∑ v ∈ (convolutionCostValues a).filter (fun v => ‖-(ν : ℂ) + v‖ < R / ‖L‖),
    Complex.exp (-v * L) * convolutionResiduePolynomial a v L) = _
  rw [hset, Finset.sum_image (fun B _ B' _ h => hφ h)]
  apply Finset.sum_congr rfl
  intro B hB
  obtain ⟨j, hj, hjB⟩ := Finset.mem_image.mp hB
  have hv : φ B = a j := by rw [← hjB]; exact hvalue j hj
  rw [hv]
  have hpoly := exactCosts_residue_eq_retained cost c₀ ν R L H hH hdom j hj
  change convolutionResiduePolynomial a (a j) L = _ at hpoly
  rw [hpoly]
  have hexp : -a j * L = -(ν : ℂ) * L - (B : ℂ) * H := by
    rw [← hvalue j hj, hjB]
    dsimp [φ]
    field_simp [hdom.1]
    <;> ring
  rw [hexp, hjB]

end Hilbert16.MixedLayers.MixedSepExpansion
