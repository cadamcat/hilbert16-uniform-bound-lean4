import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourConvSplit
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:544–548`.

First show Kneg>=0 from its nonnegative max summands. The radius implies Kneg*norm(h)<=1/4. For high A_j, if B_j>=0 use haff at a=A_j-nu and subtract B*h of norm<=1/4. If B_j<0 use J.negative_slope and the reverse triangle inequality. Both give norm denominator>=A_j/4 at A_j>2nu+1.
Constants: high factor4/A_j throughout the sector; radius1/(4*(1+Kneg)). -/
theorem mixedRetained_high_margin {S : MixedSpec} (J : MixedSmallCostControl S)
    (haff : ∀ (a b : ℝ) (h : ℂ), 0 ≤ a → 0 ≤ b → -‖h‖ / 2 ≤ h.re →
      a / 2 ≤ ‖(a : ℂ) + (b : ℂ) * h‖) :
    0 < mixedRetainedRadius S ∧ ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h,
    MixedRetainedSector S B h → ∀ j, 2 * ν + 1 < mixedMainCost T.cost 0 j →
      mixedMainCost T.cost 0 j / 4 ≤ ‖mixedRetainedDenominator T ν B h j‖ := by
  have hK : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    positivity
  have hrad : 0 < mixedRetainedRadius S := by
    unfold mixedRetainedRadius
    positivity
  refine ⟨hrad, ?_⟩
  intro ν hν T B h hsector j hj
  rcases hsector with ⟨_, hhnorm, hhreal, hhB⟩
  let A : ℝ := mixedMainCost T.cost 0 j
  let b : ℝ := (T.cost j).2
  have hA : 2 * ν + 1 < A := hj
  have hA0 : 0 ≤ A := by
    exact (J.main_nonnegative T j)
  have ha0 : 0 ≤ A - ν := by linarith
  have haff_lower : A / 4 ≤ (A - ν) / 2 - 1 / 4 := by
    linarith
  have hBshift : ‖(B : ℂ) * h‖ ≤ 1 / 4 := hhB
  have hden : mixedRetainedDenominator T ν B h j =
      ((A - ν : ℝ) : ℂ) + (b : ℂ) * h - (B : ℂ) * h := by
    simp [mixedRetainedDenominator, mixedMainCost, A, b]
    push_cast
    ring
  rw [hden]
  by_cases hb : 0 ≤ b
  · have hbase : (A - ν) / 2 ≤
        ‖((A - ν : ℝ) : ℂ) + (b : ℂ) * h‖ := by
      exact haff (A - ν) b h ha0 hb hhreal
    have htriangle := norm_add_le
      ((((A - ν : ℝ) : ℂ) + (b : ℂ) * h) - (B : ℂ) * h) ((B : ℂ) * h)
    have hsum :
        (((A - ν : ℝ) : ℂ) + (b : ℂ) * h - (B : ℂ) * h) + (B : ℂ) * h =
          ((A - ν : ℝ) : ℂ) + (b : ℂ) * h := by ring
    rw [hsum] at htriangle
    linarith [hbase, hBshift, haff_lower]
  · have hbneg : b < 0 := lt_of_not_ge hb
    have hjslope : -(mixedNegativeSlopeConstant S * A) ≤ b := by
      simpa [b, A, mixedMainCost] using J.negative_slope T j
    have habs : |b| ≤ mixedNegativeSlopeConstant S * A := by
      rw [abs_of_neg hbneg]
      linarith
    have hKprod : mixedNegativeSlopeConstant S * A * ‖h‖ ≤ A / 4 := by
      have hnorm' : ‖h‖ ≤ 1 / (4 * (1 + mixedNegativeSlopeConstant S) ) := by
        simpa [mixedRetainedRadius] using hhnorm
      have hKA : 0 ≤ mixedNegativeSlopeConstant S * A := mul_nonneg hK hA0
      have hfrac : mixedNegativeSlopeConstant S / (4 * (1 + mixedNegativeSlopeConstant S)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc
        mixedNegativeSlopeConstant S * A * ‖h‖ ≤
            mixedNegativeSlopeConstant S * A * (1 / (4 * (1 + mixedNegativeSlopeConstant S))) :=
          mul_le_mul_of_nonneg_left hnorm' hKA
        _ = A * (mixedNegativeSlopeConstant S / (4 * (1 + mixedNegativeSlopeConstant S))) := by
          field_simp
        _ ≤ A * (1 / 4) := mul_le_mul_of_nonneg_left hfrac hA0
        _ = A / 4 := by ring
    have hbpart : ‖(b : ℂ) * h‖ ≤ A / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg h)).trans hKprod
    have hrealnorm : ‖((A - ν : ℝ) : ℂ)‖ = A - ν := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
    have hfirst := norm_add_le
      ((((A - ν : ℝ) : ℂ) + (b : ℂ) * h)) (-((b : ℂ) * h))
    have hfirst_eq :
        (((A - ν : ℝ) : ℂ) + (b : ℂ) * h) + (-((b : ℂ) * h)) =
          ((A - ν : ℝ) : ℂ) := by simp
    rw [hfirst_eq, norm_neg, hrealnorm] at hfirst
    have hsecond := norm_add_le
      ((((A - ν : ℝ) : ℂ) + (b : ℂ) * h - (B : ℂ) * h)) ((B : ℂ) * h)
    have hsecond_eq :
        ((((A - ν : ℝ) : ℂ) + (b : ℂ) * h - (B : ℂ) * h)) + (B : ℂ) * h =
          ((A - ν : ℝ) : ℂ) + (b : ℂ) * h := by ring
    rw [hsecond_eq] at hsecond
    have hgoal : A / 4 ≤
        ‖((A - ν : ℝ) : ℂ) + (b : ℂ) * h - (B : ℂ) * h‖ := by
      linarith [hfirst, hsecond, hbpart, hBshift, hA]
    exact hgoal

end Hilbert16.MixedLayers
