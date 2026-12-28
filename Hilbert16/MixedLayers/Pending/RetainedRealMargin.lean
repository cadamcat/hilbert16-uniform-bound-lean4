import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:611–675`.

Set C=h inverse and factor a+b*h=(a*h)*(C+b/a), a=A_j-nu nonzero. RealGap gives norm(C+b/a)>=sigma by its real part. J.main_gap gives abs(a)>=1/D, hence norm denominator>=sigma/(D*norm C).
Constants: real detuning persists at every imaginary part; sigma is chosen by safe columns. -/
theorem mixedRetained_real_margin {S : MixedSpec} (J : MixedSmallCostControl S) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ (h : ℂ) (sigma : ℝ), h ≠ 0 → 0 < sigma →
    MixedRetainedRealGap T ν B h⁻¹ sigma →
    0 < sigma / ((mixedRateDenominator S : ℝ) * ‖h⁻¹‖) ∧
      MixedRetainedLowMargin T ν B h (sigma / ((mixedRateDenominator S : ℝ) * ‖h⁻¹‖)) := by
  intro ν hν T B hgroup h sigma hh hs hrealGap
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hCpos : 0 < ‖h⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hh)
  refine ⟨div_pos hs (mul_pos hDpos hCpos), ?_⟩
  intro j hj hlow
  classical
  obtain ⟨g, hg⟩ := hgroup
  have hg' : mixedMainCost T.cost 0 g = ν ∧ (T.cost g).2 = B := by
    simpa [mixedSlopeGroup, mixedCollisionCluster] using hg
  have hmainNe : mixedMainCost T.cost 0 j - ν ≠ 0 := by
    intro hzero
    apply hj
    simp [mixedCollisionCluster, sub_eq_zero.mp hzero]
  have hcostNe : (T.cost j).1 ≠ (T.cost g).1 := by
    intro hcost
    apply hmainNe
    have hsame : mixedMainCost T.cost 0 j = mixedMainCost T.cost 0 g := by
      simp [mixedMainCost, hcost]
    rw [hsame, hg'.1]
    ring
  have hgval : ((T.cost g).1 : ℝ) = ν := by
    simpa [mixedMainCost] using hg'.1
  have hmainGap : 1 / (mixedRateDenominator S : ℝ) ≤
      |mixedMainCost T.cost 0 j - ν| := by
    have h := J.main_gap T j g hcostNe
    have hrepr : mixedMainCost T.cost 0 j - ν =
        ((T.cost j).1 : ℝ) - ((T.cost g).1 : ℝ) := by
      rw [← hgval]
      simp [mixedMainCost]
    simpa [hrepr] using h
  let a : ℝ := mixedMainCost T.cost 0 j - ν
  let b : ℝ := ((T.cost j).2 : ℝ) - (B : ℝ)
  let C : ℂ := h⁻¹
  let z : ℂ := (a : ℂ) + (b : ℂ) * h
  have haNe : a ≠ 0 := by
    simpa [a] using hmainNe
  have hdetune : sigma ≤ |C.re + b / a| := by
    simpa [C, b, a] using hrealGap j hj hlow
  have hdenom : mixedRetainedDenominator T ν B h j = z := by
    simp [mixedRetainedDenominator, z, a, b, mixedMainCost]
  have hprod : (z * C).re = a * (C.re + b / a) := by
    have hmul : z * C = (a : ℂ) * C + (b : ℂ) := by
      dsimp [z]
      calc
        ((a : ℂ) + (b : ℂ) * h) * C = (a : ℂ) * C + (b : ℂ) * (h * C) := by ring
        _ = (a : ℂ) * C + (b : ℂ) := by simp [C, hh]
    calc
      (z * C).re = ((a : ℂ) * C + (b : ℂ)).re := by rw [hmul]
      _ = a * C.re + b := by simp [Complex.add_re, Complex.mul_re]
      _ = a * (C.re + b / a) := by field_simp [haNe] <;> ring
  have habs : |a| * sigma ≤ |(z * C).re| := by
    calc
      |a| * sigma ≤ |a| * |C.re + b / a| :=
        mul_le_mul_of_nonneg_left hdetune (abs_nonneg a)
      _ = |(z * C).re| := by rw [← abs_mul, ← hprod]
  have hnorm : |(z * C).re| ≤ ‖z‖ * ‖C‖ := by
    calc
      |(z * C).re| ≤ ‖z * C‖ := Complex.abs_re_le_norm (z * C)
      _ = ‖z‖ * ‖C‖ := norm_mul z C
  have hscale : sigma / (mixedRateDenominator S : ℝ) ≤ ‖z‖ * ‖C‖ := by
    calc
      sigma / (mixedRateDenominator S : ℝ) =
          (1 / (mixedRateDenominator S : ℝ)) * sigma := by ring
      _ ≤ |a| * sigma := mul_le_mul_of_nonneg_right hmainGap (le_of_lt hs)
      _ ≤ ‖z‖ * ‖C‖ := le_trans habs hnorm
  have hzbound : sigma / (mixedRateDenominator S : ℝ) / ‖C‖ ≤ ‖z‖ :=
    (div_le_iff₀ hCpos).2 hscale
  have hzbound' : sigma / ((mixedRateDenominator S : ℝ) * ‖h⁻¹‖) ≤ ‖z‖ := by
    change sigma / ((mixedRateDenominator S : ℝ) * ‖C‖) ≤ ‖z‖
    simpa only [div_div] using hzbound
  have hfinal : sigma / ((mixedRateDenominator S : ℝ) * ‖h⁻¹‖) ≤
      ‖mixedRetainedDenominator T ν B h j‖ := by
    rw [hdenom]
    exact hzbound'
  exact hfinal

end Hilbert16.MixedLayers
