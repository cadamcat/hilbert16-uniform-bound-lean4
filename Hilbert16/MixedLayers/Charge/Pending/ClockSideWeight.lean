import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.InitialUses
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. Unfold `sideWeight` and put `s = ∑ l, |mixedRatioCoeff A l| ≥ 0`.
The last factor is at least `2 + 4 * s`, using `extraWeight_nonneg` and `labelWeight_nonneg`.
The derivative, prefix and dimension factors are at least one, and the budget factor is nonnegative.
Discard the nonnegative transition and detuning reserves, multiply the inequalities, and normalize
`(2 + 2 * B) * (2 + 4 * s) = 4 * (1 + B) * (1 + 2 * s)`.
Source: `08-mixed.tex:220–240,494–517`. -/
/-- The side weight of a charge plan pays the affine clock coefficient mass at every request. -/
theorem MixedChargeChart.clock_sideWeight (X : MixedChargeChart G c₀ word A)
    (W : PacketRequest m n k b) :
    4 * (1 + maxTransitionBudget W) * (1 + 2 * ∑ l : Fin m, |mixedRatioCoeff A l|) ≤
      X.sideWeight W := by
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.sum_nonneg fun _ _ => X.labelWeight_nonneg _
  have hx := X.extraWeight_nonneg
  have hsum : 0 ≤ ∑ l, |mixedRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB := maxTransitionBudget_nonneg W
  have hD : (1 : ℝ) ≤ 1 + (maxDerivativeLength W : ℝ) := by
    have : (0 : ℝ) ≤ maxDerivativeLength W := Nat.cast_nonneg _
    linarith
  have hP : (1 : ℝ) ≤ 1 + maxPrefixMass W := by
    linarith [maxPrefixMass_nonneg W]
  have hDim : (1 : ℝ) ≤ (m : ℝ) + 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hDP : (1 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) := by
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) :=
        mul_le_mul hD (by linarith [hP]) (by norm_num) (by linarith [hD])
  have hF : (1 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3) := by
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ ((1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W)) * ((m : ℝ) + 3) :=
        mul_le_mul hDP hDim (by norm_num) (by linarith [hDP])
      _ = (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3) := by ring
  have hF0 : (0 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3) := by
    linarith
  have hB2 : 0 ≤ 2 + 2 * maxTransitionBudget W := by linarith
  have hinner0 : 0 ≤ 2 + 4 * ∑ l, |mixedRatioCoeff A l| := by linarith
  have hinner : 2 + 4 * ∑ l, |mixedRatioCoeff A l| ≤
      2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l := by
    linarith
  unfold sideWeight
  calc
    4 * (1 + maxTransitionBudget W) * (1 + 2 * ∑ l, |mixedRatioCoeff A l|)
        = (2 + 2 * maxTransitionBudget W) * (2 + 4 * ∑ l, |mixedRatioCoeff A l|) := by ring
      _ ≤ ((2 + 2 * maxTransitionBudget W) * (2 + 4 * ∑ l, |mixedRatioCoeff A l|)) *
            ((1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3)) :=
          le_mul_of_one_le_right (mul_nonneg hB2 hinner0) hF
      _ = (2 + 2 * maxTransitionBudget W) *
            ((1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3)) *
            (2 + 4 * ∑ l, |mixedRatioCoeff A l|) := by ring
      _ ≤ (2 + 2 * maxTransitionBudget W) *
            ((1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3)) *
            (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg hB2 hF0)
      _ = (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) *
            (1 + maxPrefixMass W) * ((m : ℝ) + 3) *
            (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) := by
          ring
      _ ≤ _ := (le_add_of_nonneg_right (X.transitionSideWeight_nonneg W)).trans
          (le_add_of_nonneg_right (X.detuningSideWeight_nonneg W))

end Hilbert16.MixedLayers
