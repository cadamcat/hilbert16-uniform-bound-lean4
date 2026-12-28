import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Expand the two intercept sums in mixedChartImbalance. Bound the norm of their difference by the two sums of norms; each intercept norm is bounded by fastImbalanceSize S, and Fin.sum_univ_add identifies the sum of all coordinate multiplicities with additiveFastDegree.
Constants: fastImbalanceSize=1+sum left intercept norms+sum right intercept norms; no damping hypothesis. -/
theorem norm_imbW_le_degree (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖imbW S μ‖ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
  change ‖(mixedChartImbalance S μ : ℂ)‖ ≤ _
  classical
  have hleft (j : Fin S.left.count) :
      ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsingle : ‖(S.left.intercept j : ℂ)‖₊ ≤
        ∑ i, ‖(S.left.intercept i : ℂ)‖₊ :=
      Finset.single_le_sum (f := fun i : Fin S.left.count =>
        ‖(S.left.intercept i : ℂ)‖₊) (fun i hi => by positivity) (Finset.mem_univ j)
    have htotal : (∑ i, ‖(S.left.intercept i : ℂ)‖₊) ≤ fastImbalanceSize S := by
      unfold fastImbalanceSize
      have hpos : (0 : NNReal) ≤ ∑ i : Fin S.right.count,
          ‖(S.right.intercept i : ℂ)‖₊ :=
        Finset.sum_nonneg (fun i hi => by positivity)
      calc
        (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) = 0 +
            ∑ i, ‖(S.left.intercept i : ℂ)‖₊ := by simp
        _ ≤ 1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊ := by
          simpa [add_comm] using
            add_le_add_right (by norm_num : (0 : NNReal) ≤ 1)
              (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊)
        _ ≤ 1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by
          simpa using add_le_add_left hpos
            (1 + ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊)
    have hNN : ‖(S.left.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := hsingle.trans htotal
    have hNNR : (‖(S.left.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [coe_nnnorm, Complex.norm_ratCast, ← Rat.norm_cast_real,
      Real.norm_eq_abs] using hNNR
  have hright (j : Fin S.right.count) :
      ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsingle : ‖(S.right.intercept j : ℂ)‖₊ ≤
        ∑ i, ‖(S.right.intercept i : ℂ)‖₊ :=
      Finset.single_le_sum (f := fun i : Fin S.right.count =>
        ‖(S.right.intercept i : ℂ)‖₊) (fun i hi => by positivity) (Finset.mem_univ j)
    have htotal : (∑ i, ‖(S.right.intercept i : ℂ)‖₊) ≤ fastImbalanceSize S := by
      unfold fastImbalanceSize
      have hpos : (0 : NNReal) ≤ ∑ i : Fin S.left.count,
          ‖(S.left.intercept i : ℂ)‖₊ :=
        Finset.sum_nonneg (fun i hi => by positivity)
      calc
        (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) = 0 +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by simp
        _ ≤ 1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by
          simpa only [zero_add, add_assoc, add_comm] using
            add_le_add_right (show (0 : NNReal) ≤
              1 + ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ by positivity)
              (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊)
    have hNN : ‖(S.right.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := hsingle.trans htotal
    have hNNR : (‖(S.right.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [coe_nnnorm, Complex.norm_ratCast, ← Rat.norm_cast_real,
      Real.norm_eq_abs] using hNNR
  have hleftCost :
      ‖(mixedLeftCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
    change ‖((∑ j : Fin S.left.count,
        S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) : ℚ) : ℂ)‖ ≤ _
    rw [Rat.cast_sum]
    push_cast
    calc
      _ ≤ ∑ j : Fin S.left.count,
          ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin S.left.count,
          (fastImbalanceSize S : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcast :
            ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ =
              ‖(S.left.intercept j : ℂ)‖ * (μ (Fin.castAdd S.right.count j) : ℝ) := by
          rw [norm_mul]
          simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (hleft j) (Nat.cast_nonneg _)
      _ = (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
        rw [← Finset.mul_sum]
  have hrightCost :
      ‖(mixedRightCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
    change ‖((∑ j : Fin S.right.count,
        S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) : ℚ) : ℂ)‖ ≤ _
    rw [Rat.cast_sum]
    push_cast
    calc
      _ ≤ ∑ j : Fin S.right.count,
          ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin S.right.count,
          (fastImbalanceSize S : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcast :
            ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ =
              ‖(S.right.intercept j : ℂ)‖ * (μ (Fin.natAdd S.left.count j) : ℝ) := by
          rw [norm_mul]
          simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (hright j) (Nat.cast_nonneg _)
      _ = (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
        rw [← Finset.mul_sum]
  change ‖((mixedRightCost S false μ - mixedLeftCost S false μ : ℚ) : ℂ)‖ ≤ _
  rw [Rat.cast_sub]
  calc
    _ ≤ ‖(mixedRightCost S false μ : ℂ)‖ +
        ‖(mixedLeftCost S false μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
        (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) :=
      add_le_add hrightCost hleftCost
    _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
      calc
        _ = (fastImbalanceSize S : ℝ) *
            ((∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
              ∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by ring
        _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
          congr 1
          simp only [additiveFastDegree, Fin.sum_univ_add, Nat.cast_sum, Nat.cast_add,
            Fin.append_left, Fin.append_right]
          ring

end Hilbert16.MixedLayers
