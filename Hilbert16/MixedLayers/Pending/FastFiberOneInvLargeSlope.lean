import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAnalyticNorm
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastNormOps
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneLargeSlope
import Hilbert16.MixedLayers.Pending.FastFiberOneSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneZero
import Hilbert16.MixedLayers.Pending.FastGraphFix
import Hilbert16.MixedLayers.Pending.FastInputFix
import Hilbert16.MixedLayers.Pending.FastInputLargeSlope
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.ImbalanceGap
import Hilbert16.MixedLayers.Pending.InputUnitTaylor
import Hilbert16.MixedLayers.Pending.JnormFieldDeriv
import Hilbert16.MixedLayers.Pending.JointProductSeries
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Pending.ProductCongrStrict
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.ScompInverse
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.Pending.SnormCongr
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormSub
import Hilbert16.MixedLayers.Pending.SnormVcomp
import Hilbert16.MixedLayers.Pending.SnormVcompSub
import Hilbert16.MixedLayers.Pending.TaylorProduct
import Hilbert16.MixedLayers.Pending.ToStateMul
import Hilbert16.MixedLayers.Pending.ToStateWderiv
import Hilbert16.MixedLayers.Pending.VcompAdd
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompChain
import Hilbert16.MixedLayers.Pending.VcompCongr
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.VcompTrunc
import Hilbert16.MixedLayers.Pending.VcompX
import Hilbert16.MixedLayers.Pending.WderivExp
import Hilbert16.MixedLayers.Pending.WderivMul
/-!
# The reciprocal of the linear output fiber at a large slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

private theorem left_intercept_norm_le_imbalanceSize_local (S : MixedSpec)
    (j : Fin S.left.count) :
    ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
  have hsum : ‖(S.left.intercept j : ℂ)‖₊ ≤
      ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ :=
    Finset.univ.single_le_sum
      (fun i hi => (bot_le : (0 : ℝ≥0) ≤ ‖(S.left.intercept i : ℂ)‖₊))
      (Finset.mem_univ j)
  have hsizeNN : ‖(S.left.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := by
    unfold fastImbalanceSize
    calc
      _ ≤ ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ := hsum
      _ ≤ (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          (1 + ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) :=
            le_add_of_nonneg_right (by positivity)
      _ = 1 + (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := by ring
  have hsizeR : ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsizeR' : (‖(S.left.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) := by
      exact_mod_cast hsizeNN
    simpa only [coe_nnnorm] using hsizeR'
  exact hsizeR

private theorem right_intercept_norm_le_imbalanceSize_local (S : MixedSpec)
    (j : Fin S.right.count) :
    ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
  have hsum : ‖(S.right.intercept j : ℂ)‖₊ ≤
      ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ :=
    Finset.univ.single_le_sum
      (fun i hi => (bot_le : (0 : ℝ≥0) ≤ ‖(S.right.intercept i : ℂ)‖₊))
      (Finset.mem_univ j)
  have hsizeNN : ‖(S.right.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := by
    unfold fastImbalanceSize
    calc
      _ ≤ ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := hsum
      _ ≤ (1 + ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) :=
            le_add_of_nonneg_left (by positivity)
      _ = 1 + (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := by ring
  have hsizeR : ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsizeR' : (‖(S.right.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) := by
      exact_mod_cast hsizeNN
    simpa only [coe_nnnorm] using hsizeR'
  exact hsizeR

private theorem mixedLeftCost_norm_le_degree_local (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedLeftCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
      (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
  unfold mixedLeftCost
  push_cast
  calc
    _ ≤ ∑ j : Fin S.left.count,
        ‖((S.left.intercept j : ℚ) * (μ (Fin.castAdd S.right.count j) : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin S.left.count,
        (fastImbalanceSize S : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hcast : ((μ (Fin.castAdd S.right.count j) : ℚ) : ℂ) =
              (μ (Fin.castAdd S.right.count j) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right
            (left_intercept_norm_le_imbalanceSize_local S j) (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem mixedRightCost_norm_le_degree_local (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedRightCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
      (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
  unfold mixedRightCost
  push_cast
  calc
    _ ≤ ∑ j : Fin S.right.count,
        ‖((S.right.intercept j : ℚ) * (μ (Fin.natAdd S.left.count j) : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin S.right.count,
        (fastImbalanceSize S : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hcast : ((μ (Fin.natAdd S.left.count j) : ℚ) : ℂ) =
              (μ (Fin.natAdd S.left.count j) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right
            (right_intercept_norm_le_imbalanceSize_local S j) (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem norm_imbW_le_degree_local (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖imbW S μ‖ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
  change ‖(mixedChartImbalance S μ : ℂ)‖ ≤ _
  rw [mixedChartImbalance]
  push_cast
  calc
    _ ≤ ‖(mixedChartRightCharge S μ : ℂ)‖ +
        ‖(mixedChartLeftCharge S μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
        (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
          exact add_le_add (mixedRightCost_norm_le_degree_local S μ)
            (mixedLeftCost_norm_le_degree_local S μ)
    _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
          have hdeg : additiveFastDegree μ =
              (∑ j : Fin S.left.count, μ (Fin.castAdd S.right.count j)) +
                ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) := by
            simp [additiveFastDegree, Fin.sum_univ_add]
          rw [show (additiveFastDegree μ : ℝ) =
                (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) +
                  ∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ) by
                exact_mod_cast hdeg]
          ring

private theorem fastInputLog_taylorData_large_slope (S : MixedSpec)
    (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
      (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖)
    (μ : MixedFastIndex S) (hμ : additiveFastDegree μ ≤ D) :
    AnalyticAt ℂ (fun v => fastInputLog S μ ((c, 0, η), v)) 0 ∧
      ∀ m, iteratedDeriv m (fun v => fastInputLog S μ ((c, 0, η), v)) 0 /
        (m.factorial : ℂ) = fastInputCoeff S c η μ m := by
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let w₀ : ℝ≥0 := (S.profileRadius / 4).toNNReal
  let r₀ : ℝ≥0 := (S.stateRadius / 8).toNNReal
  let x : MixedChartParameter S := (c, 0, η)
  have hw₀real : (w₀ : ℝ) = S.profileRadius / 4 := by
    dsimp [w₀]
    exact Real.coe_toNNReal _ (div_nonneg S.profileRadius_positive.le (by norm_num))
  have hr₀real : (r₀ : ℝ) = S.stateRadius / 8 := by
    dsimp [r₀]
    exact Real.coe_toNNReal _ (div_nonneg S.stateRadius_positive.le (by norm_num))
  have hw₀ : 4 * (w₀ : ℝ) ≤ S.profileRadius := by rw [hw₀real]; nlinarith
  have hinput := inputSer_norm_le_of_large_slope S h hη (w := w₀) hw₀ hD hbig
  have hJ : jnorm T w₀ r₀ (inputSer S x) ≤
      ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ *
        (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
          (2 / S.stateRadius + 1))) + (r₀ : ℝ≥0∞) := by
    calc
      _ ≤ snorm T w₀ (PowerSeries.coeff 0 (inputSer S x)) +
          (r₀ : ℝ≥0∞) * jnorm T w₀ r₀ (PowerSeries.derivative (inputSer S x)) :=
        jnorm_inputSer_le x T w₀ r₀
      _ ≤ ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ *
          (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
            (2 / S.stateRadius + 1))) + (r₀ : ℝ≥0∞) := by
        have hrow : snorm T w₀ (PowerSeries.coeff 0 (inputSer S x)) ≤
            ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ *
              (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
                (2 / S.stateRadius + 1))) := by
          simpa [T, x] using hinput.2.1
        have hderiv : jnorm T w₀ r₀ (PowerSeries.derivative (inputSer S x)) ≤ 1 := by
          simpa [T, r₀, x] using hinput.1
        calc
          _ ≤ ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ *
              (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
                (2 / S.stateRadius + 1))) + (r₀ : ℝ≥0∞) * 1 :=
            add_le_add hrow (mul_le_mul_of_nonneg_left hderiv (by positivity))
          _ = _ := by simp
  have hJlt : jnorm T w₀ r₀ (inputSer S x) < ⊤ := by
    refine lt_of_le_of_lt hJ ?_
    simp
  let a : ℕ → ℂ := fun m => fastInputCoeff S c η μ m
  let u : ℕ → ℝ≥0 := fun m => ‖a m‖₊ * r₀ ^ m
  let wpow : ℝ≥0∞ := (w₀ : ℝ≥0∞) ^ additiveFastDegree μ
  have hwpos : 0 < w₀ := by
    dsimp [w₀]
    exact Real.toNNReal_pos.mpr (div_pos S.profileRadius_positive (by norm_num))
  have hwpowpos : 0 < wpow := by
    dsimp [wpow]
    positivity
  have huTerm (m : ℕ) : (u m : ℝ≥0∞) * wpow ≤
      snorm T w₀ (PowerSeries.coeff m (inputSer S x)) * (r₀ : ℝ≥0∞) ^ m := by
    have hcoeff := coeff_le_snorm (T := T) (w := w₀)
      (PowerSeries.coeff m (inputSer S x)) (μ := μ) ⟨by trivial, hμ⟩
    rw [cf_inputSer] at hcoeff
    have hcast : (u m : ℝ≥0∞) =
        (‖a m‖₊ : ℝ≥0∞) * (r₀ : ℝ≥0∞) ^ m := by
      simp [u, ENNReal.coe_mul]
    rw [hcast]
    calc
      ((‖a m‖₊ : ℝ≥0∞) * (r₀ : ℝ≥0∞) ^ m) * wpow =
          ((‖a m‖₊ : ℝ≥0∞) * wpow) * (r₀ : ℝ≥0∞) ^ m := by ring
      _ ≤ snorm T w₀ (PowerSeries.coeff m (inputSer S x)) * (r₀ : ℝ≥0∞) ^ m :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := rfl
  have hsumWeighted : (∑' m : ℕ, (u m : ℝ≥0∞)) * wpow ≤
      jnorm T w₀ r₀ (inputSer S x) := by
    calc
      _ = ∑' m : ℕ, (u m : ℝ≥0∞) * wpow := by rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' m : ℕ,
          snorm T w₀ (PowerSeries.coeff m (inputSer S x)) * (r₀ : ℝ≥0∞) ^ m :=
        ENNReal.tsum_le_tsum fun m => by simpa [pow_zero, one_mul] using huTerm m
      _ = _ := rfl
  have hu_ne_top : (∑' m : ℕ, (u m : ℝ≥0∞)) ≠ ⊤ := by
    intro huTop
    have htop : (∑' m : ℕ, (u m : ℝ≥0∞)) * wpow = ⊤ := by
      rw [huTop]
      simp [ne_of_gt hwpowpos]
    have htop_le : (⊤ : ℝ≥0∞) ≤ jnorm T w₀ r₀ (inputSer S x) := by
      rw [← htop]
      exact hsumWeighted
    exact hJlt.ne (top_le_iff.mp htop_le)
  have huSummable : Summable u :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hu_ne_top
  have hsumNorm : Summable (fun m : ℕ => ‖a m‖ * (r₀ : ℝ) ^ m) := by
    have hcoe := NNReal.summable_coe.mpr huSummable
    refine hcoe.congr ?_
    intro m
    simp [u, a, hr₀real, coe_nnnorm, mul_comm]
  let f : ℂ → ℂ := fun v => ∑' m : ℕ, a m * v ^ m
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrepr : HasFPowerSeriesAt f p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by
      change 0 < (r₀ : ℝ)
      rw [hr₀real]
      exact div_pos S.stateRadius_positive (by norm_num))] with v hv
    have hv' : ‖v‖ < (r₀ : ℝ) := by simpa using hv
    have hs : Summable (fun m : ℕ => v ^ m • p.coeff m) := by
      apply Summable.of_norm_bounded hsumNorm
      intro m
      simp only [norm_smul, norm_pow, p, FormalMultilinearSeries.coeff_ofScalars]
      calc
        ‖v‖ ^ m * ‖a m‖ ≤ (r₀ : ℝ) ^ m * ‖a m‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v) hv'.le m)
            (norm_nonneg _)
        _ = ‖a m‖ * (r₀ : ℝ) ^ m := by ring
    simpa [f, p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hs.hasSum
  have hderiv := hrepr.analyticAt.hasFPowerSeriesAt
  have hcoeff' : ∀ m, iteratedDeriv m f 0 / (m.factorial : ℂ) = a m := by
    intro m
    have hm := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m)
      (hrepr.eq_formalMultilinearSeries hderiv)
    simpa [f, p, FormalMultilinearSeries.coeff_ofScalars] using hm.symm
  refine ⟨?_, ?_⟩
  · simpa [f, a, fastInputLog, x] using hrepr.analyticAt
  · intro m
    simpa [f, a, fastInputLog, x] using hcoeff' m

private theorem input_divisor_large_slope_local (S : MixedSpec) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    {μ : MixedFastIndex S} (hμ : additiveFastDegree μ ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ‖c‖ / 2 ≤
      ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * c‖ := by
  have hdeg : (additiveFastDegree μ : ℝ) ≤ D := by exact_mod_cast hμ
  have himb : ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      (fastImbalanceSize S : ℝ) * D := by
    calc
      _ = ‖imbW S μ‖ := by simp [imbW]
      _ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) :=
        norm_imbW_le_degree_local S μ
      _ ≤ (fastImbalanceSize S : ℝ) * D := by gcongr
  have hsmall : ‖(mixedChartImbalance S μ : ℂ)‖ ≤ ‖c‖ / 2 := by linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htri : (m : ℝ) * ‖c‖ - ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * c‖ := by
    calc
      _ = ‖(m : ℂ) * c‖ - ‖(mixedChartImbalance S μ : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖(m : ℂ) * c - (mixedChartImbalance S μ : ℂ)‖ := norm_sub_norm_le _ _
      _ = _ := by rw [norm_sub_rev]
  nlinarith [norm_nonneg c]

private theorem fastInputRhs_zero_index_large_slope_local (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) (h : MixedFastIndex S → ℕ → ℂ) (m : ℕ) :
    fastInputRhs S η h 0 m = 0 := by
  have hTaylor (j : ℕ) : fastTaylor S η 0 j = 0 := by
    simp [fastTaylor, fastField]
  unfold fastInputRhs
  rw [hTaylor]
  have hprod :
      mixedCoefficientProduct
          (fun ν => fastTaylor S η (jointFront S ν) (jointLast S ν))
          (fun ν => ((jointLast S ν : ℂ) + 1) * h (jointFront S ν) (jointLast S ν + 1))
          (jointIndex S 0 m) = 0 := by
    calc
      _ = mixedCoefficientProduct
          (fun ν => fastTaylor S η (jointFront S ν) (jointLast S ν)) (fun _ => 0)
          (jointIndex S 0 m) := by
        apply mixedCoefficientProduct_congr_right
        intro ν hν hne
        have hfront : jointFront S (jointIndex S 0 m - ν) = 0 := by
          ext i
          have hνi : ν (Fin.castAdd 1 i) = 0 := by
            have hi := hν (Fin.castAdd 1 i)
            have hi' : ν (Fin.castAdd 1 i) ≤ 0 := by
              simpa [jointIndex, Fin.append_left] using hi
            exact Nat.eq_zero_of_le_zero hi'
          simp [jointFront, jointIndex, Fin.append_left, hνi]
        rw [hfront] at hne
        exact (hne (hTaylor _)).elim
      _ = 0 := by simp [mixedCoefficientProduct, finiteFastPolynomial]
  rw [hprod]
  simp

private theorem fastInputCoeff_equation_large_slope_local (S : MixedSpec) {c : ℂ}
    (hc : 0 < ‖c‖) {η : ComplexSpace S.ordinaryDimension} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖) {μ : MixedFastIndex S}
    (hμ : additiveFastDegree μ ≤ D) (m : ℕ) :
    ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) * fastInputCoeff S c η μ m =
      (if m = 0 then fastBeta S μ (c, 0, η) else 0) +
        fastInputRhs S η (fastInputCoeff S c η) μ m := by
  by_cases hμ0 : μ = 0
  · subst μ
    have hcoeff : fastInputCoeff S c η 0 m = 0 := by
      rw [fastInputCoeff_fix]
      simp [fastInputStep]
    have hrhs : fastInputRhs S η (fastInputCoeff S c η) 0 m = 0 :=
      fastInputRhs_zero_index_large_slope_local S η _ m
    simp [hcoeff, hrhs, fastBeta]
  · by_cases hm : m = 0
    · subst m
      by_cases himb : mixedChartImbalance S μ = 0
      · have hcoeff : fastInputCoeff S c η μ 0 = 0 := by
          rw [fastInputCoeff_fix]
          simp [fastInputStep, hμ0, himb]
        have hbeta : fastBeta S μ (c, 0, η) =
            -fastInputRhs S η (fastInputCoeff S c η) μ 0 := by
          simp [fastBeta, hμ0, himb]
        rw [hcoeff, hbeta]
        simp
      · have hdiv : (mixedChartImbalance S μ : ℂ) ≠ 0 := by exact_mod_cast himb
        have hcoeff : fastInputCoeff S c η μ 0 =
            fastInputRhs S η (fastInputCoeff S c η) μ 0 /
              (mixedChartImbalance S μ : ℂ) := by
          rw [fastInputCoeff_fix]
          simp [fastInputStep, hμ0, himb]
        have hbeta : fastBeta S μ (c, 0, η) = 0 := by
          simp [fastBeta, hμ0, himb]
        calc
          ((mixedChartImbalance S μ : ℂ) - ((0 : ℕ) : ℂ) * c) *
              fastInputCoeff S c η μ 0 =
              (mixedChartImbalance S μ : ℂ) *
                (fastInputRhs S η (fastInputCoeff S c η) μ 0 /
                  (mixedChartImbalance S μ : ℂ)) := by rw [hcoeff]; simp
          _ = fastInputRhs S η (fastInputCoeff S c η) μ 0 := mul_div_cancel₀ _ hdiv
          _ = (if 0 = 0 then fastBeta S μ (c, 0, η) else 0) +
                fastInputRhs S η (fastInputCoeff S c η) μ 0 := by simp [hbeta]
    · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hnorm : (m : ℝ) * ‖c‖ / 2 ≤
          ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * c‖ :=
        input_divisor_large_slope_local S hD hμ hmpos
      have hmulpos : 0 < (m : ℝ) * ‖c‖ / 2 :=
        div_pos (mul_pos (by exact_mod_cast hmpos) hc) (by norm_num)
      have hdiv : (mixedChartImbalance S μ : ℂ) - (m : ℂ) * c ≠ 0 :=
        (norm_pos_iff.mp (lt_of_lt_of_le hmulpos hnorm))
      have hcoeff : fastInputCoeff S c η μ m =
          fastInputRhs S η (fastInputCoeff S c η) μ m /
            ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) := by
        rw [fastInputCoeff_fix]
        simp [fastInputStep, hμ0, hm]
      calc
        ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) * fastInputCoeff S c η μ m =
            ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) *
              (fastInputRhs S η (fastInputCoeff S c η) μ m /
                ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c)) := by rw [hcoeff]
        _ = fastInputRhs S η (fastInputCoeff S c η) μ m := mul_div_cancel₀ _ hdiv
        _ = (if m = 0 then fastBeta S μ (c, 0, η) else 0) +
              fastInputRhs S η (fastInputCoeff S c η) μ m := by simp [hm]

private theorem cf_inputRhsSer_large_slope_local (S : MixedSpec)
    (x : MixedChartParameter S) (μ : MixedFastIndex S) (m : ℕ) :
    cf (PowerSeries.coeff m (inputRhsSer S x)) μ =
      -fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m := by
  have hFrontAppend (κ : MixedFastIndex S) (j : ℕ) :
      jointFront S (Fin.append κ (fun _ : Fin 1 => j)) = κ := by
    funext i
    exact Fin.append_left κ (fun _ : Fin 1 => j) i
  have hLastAppend (κ : MixedFastIndex S) (j : ℕ) :
      jointLast S (Fin.append κ (fun _ : Fin 1 => j)) = j := by
    have hindex : Fin.last (S.left.count + S.right.count) =
        Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
      apply Fin.ext
      rfl
    rw [jointLast, hindex, Fin.append_right]
  have hFieldCoeff (j : ℕ) :
      cf (PowerSeries.coeff j (fieldSer S x.2.2)) μ = fastTaylor S x.2.2 μ j := by
    simp [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser, fastTaylor]
  let a : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ν =>
    fastTaylor S x.2.2 (jointFront S ν) (jointLast S ν)
  have hA : jser a = fieldSer S x.2.2 := by
    apply PowerSeries.ext
    intro j
    apply MvPowerSeries.ext
    intro d
    simp [a, jser, fieldSer, taylorSeries, fastTaylor, hFrontAppend, hLastAppend]
  let b : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ν =>
    ((jointLast S ν : ℂ) + 1) *
      fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν + 1)
  have hBser : jser b = PowerSeries.derivative (inputSer S x) := by
    apply PowerSeries.ext
    intro j
    apply MvPowerSeries.ext
    intro d
    rw [PowerSeries.coeff_derivative]
    simp only [jser, PowerSeries.coeff_mk, b, hFrontAppend, hLastAppend,
      inputSer, PowerSeries.coeff_mk]
    have hcast :
        (↑(j + 1) : FastSeries (S.left.count + S.right.count)) =
          MvPowerSeries.C (↑(j + 1) : ℂ) :=
      (map_natCast (MvPowerSeries.C) (j + 1)).symm
    conv_rhs => rw [← Nat.cast_add_one]
    rw [hcast, MvPowerSeries.coeff_mul_C]
    simp only [MvPowerSeries.coeff_apply, ser]
    push_cast
    ring
  have hProduct :
      mixedCoefficientProduct a b (jointIndex S μ m) =
        cf (PowerSeries.coeff m
          (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ := by
    calc
      mixedCoefficientProduct a b (jointIndex S μ m) =
          mixedCoefficientProduct a b (Fin.append μ (fun _ : Fin 1 => m)) := rfl
      _ = cf (PowerSeries.coeff m (jser a * jser b)) μ := jointProduct_eq_cf a b μ m
      _ = _ := by rw [hA, hBser]
  have hC (a : ℂ) (s : FastSeries (S.left.count + S.right.count)) :
      cf (MvPowerSeries.C a * s) μ = a * cf s μ := by
    simp only [cf, MvPowerSeries.coeff_C_mul]
  have hTaylorScalar :
      cf (MvPowerSeries.C ((m : ℂ) + 1) *
        PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ =
          ((m : ℂ) + 1) * fastTaylor S x.2.2 μ (m + 1) := by
    calc
      _ = ((m : ℂ) + 1) *
          cf (PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ := hC _ _
      _ = _ := by rw [hFieldCoeff]
  have hDerivField :
      cf (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S x.2.2))) μ =
        ((m : ℂ) + 1) * fastTaylor S x.2.2 μ (m + 1) := by
    rw [PowerSeries.coeff_derivative, cf_mul_natCast_add_one, hFieldCoeff]
    ring
  unfold inputRhsSer
  rw [map_add, cf_add', hDerivField]
  have hcfProduct :
      cf (PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ =
        mixedCoefficientProduct a b (jointIndex S μ m) := hProduct.symm
  rw [hcfProduct]
  simp only [fastInputRhs]
  ring

private theorem fastInput_series_large_slope_local (S : MixedSpec)
    {η : ComplexSpace S.ordinaryDimension} {c : ℂ} {D : ℕ}
    (hc : 0 < ‖c‖) (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (m : ℕ) :
    AgreeOn (degLE Set.univ D)
      (wderiv (imbW S) (PowerSeries.coeff m (inputSer S (c, 0, η))) -
        MvPowerSeries.C ((m : ℂ) * c) * PowerSeries.coeff m (inputSer S (c, 0, η)))
      ((if m = 0 then betaSer S (c, 0, η) else 0) -
        MvPowerSeries.C ((m : ℂ) + 1) *
          PowerSeries.coeff (m + 1) (fieldSer S η) -
        PowerSeries.coeff m (fieldSer S η * PowerSeries.derivative (inputSer S (c, 0, η)))) := by
  let x : MixedChartParameter S := (c, 0, η)
  intro μ hμ
  have hμD : additiveFastDegree μ ≤ D := hμ.2
  have hInputCoeff : cf (PowerSeries.coeff m (inputSer S x)) μ =
      fastInputCoeff S c η μ m := by
    simp [x, inputSer, PowerSeries.coeff_mk, cf_ser]
  have hBetaCoeff : cf (if m = 0 then betaSer S x else 0) μ =
      (if m = 0 then fastBeta S μ x else 0) := by
    by_cases hm : m = 0
    · subst m
      simp [betaSer, cf_ser]
    · simp [hm, cf]
  have hFieldCoeff (j : ℕ) :
      cf (PowerSeries.coeff j (fieldSer S η)) μ = fastTaylor S η μ j := by
    simp [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser, fastTaylor]
  have hC (a : ℂ) (s : FastSeries (S.left.count + S.right.count)) :
      cf (MvPowerSeries.C a * s) μ = a * cf s μ := by
    simp [cf, MvPowerSeries.coeff_C_mul]
  have hTaylorScalar :
      cf (MvPowerSeries.C ((m : ℂ) + 1) *
        PowerSeries.coeff (m + 1) (fieldSer S η)) μ =
          ((m : ℂ) + 1) * fastTaylor S η μ (m + 1) := by
    calc
      _ = ((m : ℂ) + 1) *
          cf (PowerSeries.coeff (m + 1) (fieldSer S η)) μ := hC _ _
      _ = _ := by rw [hFieldCoeff]
  have hDerivField :
      cf (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η))) μ =
        ((m : ℂ) + 1) * fastTaylor S η μ (m + 1) := by
    rw [PowerSeries.coeff_derivative, cf_mul_natCast_add_one, hFieldCoeff]
    ring
  have hderivEq :
      cf (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η))) μ =
        cf (MvPowerSeries.C ((m : ℂ) + 1) *
          PowerSeries.coeff (m + 1) (fieldSer S η)) μ :=
    hDerivField.trans hTaylorScalar.symm
  have hInputRhsCoeff :
      cf (PowerSeries.coeff m (inputRhsSer S x)) μ =
        cf (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η))) μ +
          cf (PowerSeries.coeff m (fieldSer S η * PowerSeries.derivative (inputSer S x))) μ := by
    rw [inputRhsSer, map_add, cf_add', hderivEq]
  have hleft :
      cf (wderiv (imbW S) (PowerSeries.coeff m (inputSer S x)) -
        MvPowerSeries.C ((m : ℂ) * c) * PowerSeries.coeff m (inputSer S x)) μ =
      ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) *
        fastInputCoeff S c η μ m := by
    calc
      _ = cf (wderiv (imbW S) (PowerSeries.coeff m (inputSer S x))) μ -
          cf (MvPowerSeries.C ((m : ℂ) * c) *
            PowerSeries.coeff m (inputSer S x)) μ := by
          simp only [cf, map_sub]
      _ = imbW S μ * fastInputCoeff S c η μ m -
          ((m : ℂ) * c) * fastInputCoeff S c η μ m := by
          rw [cf_wderiv, hInputCoeff]
          have hmul : cf (MvPowerSeries.C ((m : ℂ) * c) *
              PowerSeries.coeff m (inputSer S x)) μ =
              ((m : ℂ) * c) * fastInputCoeff S c η μ m := by
            rw [hC, hInputCoeff]
          rw [hmul]
      _ = _ := by simp [imbW]; ring
  have hEq := fastInputCoeff_equation_large_slope_local (η := η) S hc hD hμD m
  have hEq' :
      ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) * fastInputCoeff S c η μ m =
        (if m = 0 then fastBeta S μ x else 0) -
          cf (PowerSeries.coeff m (inputRhsSer S x)) μ := by
    rw [cf_inputRhsSer_large_slope_local]
    simpa [sub_neg_eq_add] using hEq
  have hright :
      cf ((if m = 0 then betaSer S x else 0) -
        MvPowerSeries.C ((m : ℂ) + 1) *
          PowerSeries.coeff (m + 1) (fieldSer S η) -
        PowerSeries.coeff m (fieldSer S η * PowerSeries.derivative (inputSer S x))) μ =
      (if m = 0 then fastBeta S μ x else 0) -
        cf (PowerSeries.coeff m (inputRhsSer S x)) μ := by
    calc
      _ = (if m = 0 then fastBeta S μ x else 0) -
          cf (MvPowerSeries.C ((m : ℂ) + 1) *
            PowerSeries.coeff (m + 1) (fieldSer S η)) μ -
          cf (PowerSeries.coeff m
            (fieldSer S η * PowerSeries.derivative (inputSer S x))) μ := by
          rw [cf_sub', cf_sub', hBetaCoeff, hTaylorScalar]
      _ = (if m = 0 then fastBeta S μ x else 0) -
          (cf (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η))) μ +
            cf (PowerSeries.coeff m
              (fieldSer S η * PowerSeries.derivative (inputSer S x))) μ) := by
          rw [← hderivEq]
          ring
      _ = (if m = 0 then fastBeta S μ x else 0) -
          cf (PowerSeries.coeff m (inputRhsSer S x)) μ := by
          rw [← hInputRhsCoeff]
  exact hleft.trans (hEq'.trans hright.symm)

private theorem fastGraph_series_large_slope_local (S : MixedSpec)
    {η : ComplexSpace S.ordinaryDimension} (hη :
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) /
      S.stateRadius ≤ ‖c‖) :
    AgreeOn (degLE Set.univ D)
      (wderiv (imbW S) (graphSer S (c, 0, η)) +
        MvPowerSeries.C c * graphSer S (c, 0, η))
      (vcomp (fieldSer S η) (graphSer S (c, 0, η))) := by
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let x : MixedChartParameter S := (c, 0, η)
  have hφ0 : (fun ν => fastGraph S ν x) 0 = 0 := fastGraph_zero x
  have hcomp (μ : MixedFastIndex S) :
      mixedStateComposition S (fastField S η) (fun ν => fastGraph S ν x) μ =
        cf (vcomp (fieldSer S η) (graphSer S x)) μ := by
    simpa [fieldSer, graphSer] using
      (mixedStateComposition_eq_cf S (fastField S η)
        (φ := fun ν => fastGraph S ν x) hφ0 μ)
  intro μ hμ
  have hleft : cf (wderiv (imbW S) (graphSer S x) +
      MvPowerSeries.C c * graphSer S x) μ =
      ((mixedChartImbalance S μ : ℂ) + c) * fastGraph S μ x := by
    have hser : cf (graphSer S x) μ = fastGraph S μ x := by
      simp [graphSer, cf_ser]
    have hmul : cf (MvPowerSeries.C c * graphSer S x) μ =
        c * cf (graphSer S x) μ := by simp [cf, MvPowerSeries.coeff_C_mul]
    rw [show cf (wderiv (imbW S) (graphSer S x) +
        MvPowerSeries.C c * graphSer S x) μ =
          cf (wderiv (imbW S) (graphSer S x)) μ +
            cf (MvPowerSeries.C c * graphSer S x) μ by simp [cf],
      cf_wderiv, hmul, hser]
    simp [imbW]
    ring
  rw [hleft, ← hcomp μ]
  by_cases hμ0 : μ = 0
  · subst μ
    have hgraph0 : fastGraph S 0 x = 0 := fastGraph_zero x
    rw [hgraph0]
    rw [hcomp 0]
    simp [cf, vcomp, fieldSer, taylorSeries, fastField, additiveFastDegree,
      ser, MvPowerSeries.coeff_apply]
  · have hfix : fastGraph S μ x =
        mixedStateComposition S (fastField S η) (fun ν => fastGraph S ν x) μ /
          ((mixedChartImbalance S μ : ℂ) + c) := by
      simpa [fastGraph, fastGraphStep, hμ0] using fastGraphCoeff_fix S c η μ
    have hc : 0 < ‖c‖ := by
      have hnum : 0 < 64 * S.field.bound *
          2 ^ (S.left.count + S.right.count) / S.stateRadius := by
        apply div_pos
        · exact mul_pos (mul_pos (by norm_num) S.field.bound_positive)
            (pow_pos (by norm_num) _)
        · exact S.stateRadius_positive
      exact lt_of_lt_of_le hnum hbig
    have hdeg : (additiveFastDegree μ : ℝ) ≤ D := by exact_mod_cast hμ.2
    have himb : ‖(mixedChartImbalance S μ : ℂ)‖ ≤
        (fastImbalanceSize S : ℝ) * D := by
      calc
        _ = ‖imbW S μ‖ := by simp [imbW]
        _ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) :=
          norm_imbW_le_degree_local S μ
        _ ≤ (fastImbalanceSize S : ℝ) * D := by gcongr
    have hsmall : ‖(mixedChartImbalance S μ : ℂ)‖ ≤ ‖c‖ / 2 := by linarith
    have htri : ‖c‖ - ‖(mixedChartImbalance S μ : ℂ)‖ ≤
        ‖(mixedChartImbalance S μ : ℂ) + c‖ := by
      calc
        _ = ‖c‖ - ‖-(mixedChartImbalance S μ : ℂ)‖ := by rw [norm_neg]
        _ ≤ ‖c - (-(mixedChartImbalance S μ : ℂ))‖ := norm_sub_norm_le _ _
        _ = _ := by congr 1 <;> ring
    have hden : ((mixedChartImbalance S μ : ℂ) + c) ≠ 0 := by
      have hpos : 0 < ‖c‖ / 2 := by positivity
      have hbound : ‖c‖ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + c‖ := by linarith
      intro hz
      rw [hz, norm_zero] at hbound
      linarith
    calc
      ((mixedChartImbalance S μ : ℂ) + c) * fastGraph S μ x =
          ((mixedChartImbalance S μ : ℂ) + c) *
            (mixedStateComposition S (fastField S η) (fun ν => fastGraph S ν x) μ /
              ((mixedChartImbalance S μ : ℂ) + c)) := by rw [hfix]
      _ = mixedStateComposition S (fastField S η) (fun ν => fastGraph S ν x) μ :=
        mul_div_cancel₀ _ hden

private theorem fastInput_chain_large_slope_local (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension} (hη :
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) /
      S.stateRadius ≤ ‖c‖) :
    AgreeOn (degLE Set.univ D)
      (wderiv (imbW S) (vcomp (inputSer S (c, 0, η)) (graphSer S (c, 0, η))))
      (betaSer S (c, 0, η) -
        vcomp (PowerSeries.derivative (fieldSer S η)) (graphSer S (c, 0, η))) := by
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let x : MixedChartParameter S := (c, 0, η)
  let φ : FastSeries (S.left.count + S.right.count) := graphSer S x
  let Hs : StateSeries (S.left.count + S.right.count) := inputSer S x
  let g : StateSeries (S.left.count + S.right.count) := fieldSer S η
  let Rhs : StateSeries (S.left.count + S.right.count) :=
    PowerSeries.C (MvPowerSeries.C c) * PowerSeries.X * PowerSeries.derivative Hs +
      PowerSeries.C (betaSer S x) - PowerSeries.derivative g - g * PowerSeries.derivative Hs
  have hT : IsLowerSet T := isLowerSet_degLE
    (by intro μ ν hνμ hμ; trivial) D
  have hc : 0 < ‖c‖ := by
    have hnum : 0 < 64 * S.field.bound *
        2 ^ (S.left.count + S.right.count) / S.stateRadius := by
      apply div_pos
      · exact mul_pos (mul_pos (by norm_num) S.field.bound_positive)
          (pow_pos (by norm_num) _)
      · exact S.stateRadius_positive
    exact lt_of_lt_of_le hnum hbig
  have hφ0 : MvPowerSeries.constantCoeff φ = 0 := by
    simpa [φ] using constantCoeff_graphSer S x
  have hrow (m : ℕ) : AgreeOn T
      (PowerSeries.coeff m (vwderiv (imbW S) Hs)) (PowerSeries.coeff m Rhs) := by
    intro μ hμ
    have hinput := fastInput_series_large_slope_local (η := η) (c := c) (D := D)
      S hc hD m μ hμ
    have hinput' := hinput
    rw [cf_sub', cf_sub'] at hinput'
    have hRhsCoeff :
        cf (PowerSeries.coeff m Rhs) μ =
          cf (MvPowerSeries.C ((m : ℂ) * c) * PowerSeries.coeff m Hs) μ +
            cf ((if m = 0 then betaSer S x else 0) -
              MvPowerSeries.C ((m : ℂ) + 1) * PowerSeries.coeff (m + 1) g -
              PowerSeries.coeff m (g * PowerSeries.derivative Hs)) μ := by
      change cf (PowerSeries.coeff m
          (PowerSeries.C (MvPowerSeries.C c) * PowerSeries.X *
            PowerSeries.derivative Hs + PowerSeries.C (betaSer S x) -
            PowerSeries.derivative g - g * PowerSeries.derivative Hs)) μ = _
      rw [coeff_inputRhsSeries S x m]
      rw [cf_add']
    have hmul : cf (MvPowerSeries.C ((m : ℂ) * c) * PowerSeries.coeff m Hs) μ =
        ((m : ℂ) * c) * cf (PowerSeries.coeff m Hs) μ := by
      simpa using (cf_C_mul ((m : ℂ) * c) (PowerSeries.coeff m Hs) μ)
    have hmain : cf (PowerSeries.coeff m (vwderiv (imbW S) Hs)) μ =
        cf (MvPowerSeries.C ((m : ℂ) * c) * PowerSeries.coeff m Hs) μ +
          cf ((if m = 0 then betaSer S x else 0) -
            MvPowerSeries.C ((m : ℂ) + 1) * PowerSeries.coeff (m + 1) g -
            PowerSeries.coeff m (g * PowerSeries.derivative Hs)) μ := by
      rw [vwderiv, PowerSeries.coeff_mk]
      rw [cf_wderiv, hmul]
      have himb := hinput'
      rw [cf_wderiv, hmul] at himb
      simp [Hs, g, x] at himb
      rw [cf_sub'] at himb
      simp [Hs, g, x]
      rw [cf_sub', cf_sub']
      linear_combination himb
    exact hmain.trans hRhsCoeff.symm
  have hin : AgreeOn T (vcomp (vwderiv (imbW S) Hs) φ) (vcomp Rhs φ) := by
    refine AgreeOn.vcomp hT (fun m μ hμ => ?_) (AgreeOn.refl T φ)
    exact hrow m μ hμ
  have hGraph := fastGraph_series_large_slope_local S hη hD hbig
  have hgr : AgreeOn T (wderiv (imbW S) φ)
      (vcomp g φ - MvPowerSeries.C c * φ) := by
    have h1 := hGraph.sub (AgreeOn.refl T (MvPowerSeries.C c * φ))
    exact AgreeOn.trans (AgreeOn.of_eq (by ring)) h1
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hsum := hin.add ((AgreeOn.refl T (vcomp (PowerSeries.derivative Hs) φ)).mul hT hgr)
  have hchain : AgreeOn T (wderiv (imbW S) (vcomp Hs φ))
      (betaSer S x - vcomp (PowerSeries.derivative g) φ) := by
    rw [wderiv_vcomp hw hφ0]
    refine hsum.trans (AgreeOn.of_eq ?_)
    rw [vcomp_sub, vcomp_sub, vcomp_add, vcomp_mul hφ0, vcomp_mul hφ0,
      vcomp_mul hφ0, vcomp_C, vcomp_C, vcomp_X hφ0]
    ring
  simpa [T, x, Hs, g, φ] using hchain

private theorem vwderiv_inputUnitSer_weight_local (S : MixedSpec)
    (x : MixedChartParameter S) {w : MixedFastIndex S → ℂ}
    (hw : IsAddWeight w) :
    vwderiv w (inputUnitSer S x) =
      inputUnitSer S x * vwderiv w (inputSer S x) := by
  have hw' : IsAddWeight (frontWeight w) := frontWeight_isAddWeight hw
  rw [inputUnitSer, ← toState_wderiv,
    show (expCoeff : ℕ → ℂ) = fun j => 1 / (j.factorial : ℂ) from rfl,
    wderiv_expSeries hw' (constantCoeff_jointInputArray S x),
    toState_mul, toState_wderiv, ← inputSer_eq_toState]

private theorem wderiv_inputUnit_vcomp_weight_local (S : MixedSpec)
    (x : MixedChartParameter S) {w : MixedFastIndex S → ℂ}
    (hw : IsAddWeight w) {φ : FastSeries (S.left.count + S.right.count)}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0) :
    wderiv w (vcomp (inputUnitSer S x) φ) =
      vcomp (inputUnitSer S x) φ * wderiv w (vcomp (inputSer S x) φ) := by
  rw [wderiv_vcomp hw hφ0, wderiv_vcomp hw hφ0,
    vwderiv_inputUnitSer_weight_local S x hw, derivative_inputUnitSer S x,
    vcomp_mul hφ0, vcomp_mul hφ0]
  ring

private theorem fastLinearLog_wderiv_large_slope_local (S : MixedSpec)
    (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension} (hη :
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) /
      S.stateRadius ≤ ‖c‖) :
    AgreeOn (degLE Set.univ D) (wderiv (imbW S) (ser (fastLinearLog S (c, 0, η))))
      (ser (fastDerivComposition S (c, 0, η)) -
        betaSer S (c, 0, η)) := by
  let x : MixedChartParameter S := (c, 0, η)
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  have hchain := fastInput_chain_large_slope_local S h hη hD hbig
  intro μ hμ
  have hb := fastDerivComposition_series S h x hη μ
  rw [cf_wderiv, cf_ser, cf_sub', cf_ser, betaSer, cf_ser]
  by_cases hbal : mixedChartImbalance S μ = 0
  · have himb : imbW S μ = 0 := by simp [imbW, hbal]
    have hchainμ := hchain μ hμ
    rw [cf_wderiv, himb, zero_mul, cf_sub'] at hchainμ
    have hβ : fastBeta S μ x = fastDerivComposition S x μ := by
      calc
        fastBeta S μ x = cf (betaSer S x) μ := by simp [betaSer, cf_ser]
        _ = cf (vcomp (PowerSeries.derivative (fieldSer S η)) (graphSer S x)) μ :=
          sub_eq_zero.mp hchainμ.symm
        _ = fastDerivComposition S x μ := hb.symm
    simp [fastLinearLog, hbal]
    linear_combination hβ
  · have himb : (mixedChartImbalance S μ : ℂ) ≠ 0 := by exact_mod_cast hbal
    simp only [fastLinearLog, hbal, if_false, imbW]
    rw [hb]
    field_simp [himb]

private theorem coordinateWeight_local {n : ℕ} (i : Fin n) :
    IsAddWeight (fun μ : Fin n → ℕ => (μ i : ℂ)) := by
  intro μ ν
  simp [Pi.add_apply, Nat.cast_add]

private theorem additiveFastDegree_mono_local {n : ℕ} {μ ν : Fin n → ℕ}
    (hμν : μ ≤ ν) : additiveFastDegree μ ≤ additiveFastDegree ν := by
  unfold additiveFastDegree
  exact Finset.sum_le_sum fun i _ => hμν i

private theorem ser_cf_local_large_slope {n : ℕ} (s : FastSeries n) :
    ser (fun μ => cf s μ) = s := by
  ext d
  simp [cf, ser, MvPowerSeries.coeff_apply]

private theorem cf_pow_congr_local_large_slope {n : ℕ} {φ ψ : FastSeries n}
    {κ : Fin n → ℕ} (h : ∀ ν, ν ≤ κ → cf φ ν = cf ψ ν) (m : ℕ) :
    cf (φ ^ m) κ = cf (ψ ^ m) κ := by
  induction m generalizing κ with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      calc
        cf (φ ^ m * φ) κ =
            mixedCoefficientProduct (fun ν => cf (φ ^ m) ν) (fun ν => cf φ ν) κ := by
              rw [← ser_cf_local_large_slope (φ ^ m), ← ser_cf_local_large_slope φ]
              exact (mixedCoefficientProduct_eq_cf _ _ κ).symm
        _ = mixedCoefficientProduct (fun ν => cf (ψ ^ m) ν) (fun ν => cf ψ ν) κ :=
              mixedCoefficientProduct_congr (fun ν hν => ih (fun μ hμ =>
                h μ (le_trans hμ hν))) h
        _ = cf (ψ ^ m * ψ) κ := by
              rw [← ser_cf_local_large_slope (ψ ^ m), ← ser_cf_local_large_slope ψ]
              exact mixedCoefficientProduct_eq_cf _ _ κ

private theorem cf_scomp_congr_local_large_slope {n : ℕ} (c : ℕ → ℂ)
    {φ ψ : FastSeries n} (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0) {κ : Fin n → ℕ}
    (h : ∀ ν, ν ≤ κ → cf φ ν = cf ψ ν) :
    cf (scomp c φ) κ = cf (scomp c ψ) κ := by
  let d := Finsupp.equivFunOnFinite.symm κ
  have hd : (⇑d : Fin n → ℕ) = κ := by
    funext i
    simp [d]
  have hD : additiveFastDegree (⇑d) ≤ additiveFastDegree κ := by rw [hd]
  let f : StateSeries n := PowerSeries.mk fun m => MvPowerSeries.C (c m)
  change MvPowerSeries.coeff d (vcomp f φ) = MvPowerSeries.coeff d (vcomp f ψ)
  calc
    MvPowerSeries.coeff d (vcomp f φ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) :=
      coeff_vcomp_of_le hφ0 (D := additiveFastDegree κ) hD
    _ = ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * ψ ^ m) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [f, PowerSeries.coeff_mk, MvPowerSeries.coeff_C_mul]
      simpa [cf] using congrArg (fun z : ℂ => c m * z)
        (cf_pow_congr_local_large_slope h m)
    _ = MvPowerSeries.coeff d (vcomp f ψ) :=
      (coeff_vcomp_of_le hψ0 (D := additiveFastDegree κ) hD).symm

private theorem cf_pow_eq_zero_of_degree_lt_local {n : ℕ} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {κ : Fin n → ℕ} {m : ℕ}
    (hdeg : additiveFastDegree κ < m) : cf (φ ^ m) κ = 0 := by
  let d := Finsupp.equivFunOnFinite.symm κ
  have hdegree : Finsupp.degree (R := ℕ) d = additiveFastDegree κ := by
    simp [d, Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum, additiveFastDegree]
  have hmorder : (m : ℕ∞) ≤ (φ ^ m).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
  have hlt : ((Finsupp.degree (R := ℕ) d : ℕ) : ℕ∞) < (φ ^ m).order := by
    rw [hdegree]
    have hdeg' : ((additiveFastDegree κ : ℕ) : ℕ∞) < (m : ℕ∞) := by
      exact_mod_cast hdeg
    exact hdeg'.trans_le hmorder
  simpa [cf, d] using (MvPowerSeries.coeff_of_lt_order hlt)

private theorem cf_toState_coeff_local {n : ℕ} (s : FastSeries (n + 1))
    (κ : Fin n → ℕ) (j : ℕ) :
    cf (PowerSeries.coeff j (toState s)) κ =
      cf s (Fin.append κ (fun _ : Fin 1 => j)) := by
  simp only [toState, jser, PowerSeries.coeff_mk]
  exact cf_ser _ _

private theorem equivFunOnFinite_zero_local_large_slope {n : ℕ} :
    Finsupp.equivFunOnFinite (0 : Fin n →₀ ℕ) = 0 := by
  funext i
  simp

private theorem equivFunOnFinite_symm_zero_local_large_slope {n : ℕ} :
    Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
  apply Finsupp.equivFunOnFinite.injective
  simp [equivFunOnFinite_zero_local_large_slope]

private theorem cf_one_local_large_slope {n : ℕ} (μ : Fin n → ℕ) :
    cf (1 : FastSeries n) μ = if μ = 0 then 1 else 0 := by
  classical
  by_cases hμ : μ = 0
  · subst μ
    unfold cf
    rw [equivFunOnFinite_symm_zero_local_large_slope, MvPowerSeries.coeff_one]
    simp
  · have hcoe : Finsupp.equivFunOnFinite.symm μ ≠ 0 := by
      intro he
      have hh := congrArg Finsupp.equivFunOnFinite he
      apply hμ
      simpa [equivFunOnFinite_zero_local_large_slope] using hh
    simp [cf, MvPowerSeries.coeff_one, hμ, hcoe]

private theorem cf_C_local_large_slope {n : ℕ} (a : ℂ) (μ : Fin n → ℕ) :
    cf (MvPowerSeries.C a : FastSeries n) μ = if μ = 0 then a else 0 := by
  classical
  by_cases hμ : μ = 0
  · subst μ
    unfold cf
    rw [equivFunOnFinite_symm_zero_local_large_slope, MvPowerSeries.coeff_C]
    simp
  · have hcoe : Finsupp.equivFunOnFinite.symm μ ≠ 0 := by
      intro he
      have hh := congrArg Finsupp.equivFunOnFinite he
      apply hμ
      simpa [equivFunOnFinite_zero_local_large_slope] using hh
    simp [cf, MvPowerSeries.coeff_C, hμ, hcoe]

private theorem cf_zero_local_large_slope {n : ℕ} (μ : Fin n → ℕ) :
    cf (0 : FastSeries n) μ = 0 := by
  simp [cf]

private theorem append_one_eq_zero_iff_local_large_slope {n : ℕ}
    (μ : Fin n → ℕ) (j : ℕ) :
    Fin.append μ (fun _ : Fin 1 => j) = 0 ↔ μ = 0 ∧ j = 0 := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (Fin.castAdd 1 i)
      simpa [Fin.append_left] using hi
    · have hj := congrFun h (Fin.last n)
      rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right] at hj
      exact hj
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.addCases (fun i => by simp [Fin.append_left])
      (fun i => by simp [Fin.append_right]) i

private theorem toState_one_local_large_slope {n : ℕ} :
    toState (1 : FastSeries (n + 1)) = 1 := by
  ext j d
  have hcf (s : FastSeries n) :
      cf s (Finsupp.equivFunOnFinite d) = MvPowerSeries.coeff d s := by simp [cf]
  rw [← hcf (PowerSeries.coeff j (toState (1 : FastSeries (n + 1)))),
    ← hcf (PowerSeries.coeff j (1 : StateSeries n))]
  rw [cf_toState_coeff_local, PowerSeries.coeff_one]
  by_cases hj : j = 0
  · subst j
    simp [cf_one_local_large_slope, append_one_eq_zero_iff_local_large_slope]
  · simp [cf_one_local_large_slope, append_one_eq_zero_iff_local_large_slope, hj,
      cf_zero_local_large_slope]

private theorem toState_pow_local_large_slope {n : ℕ} (s : FastSeries (n + 1))
    (m : ℕ) : toState (s ^ m) = (toState s) ^ m := by
  induction m with
  | zero => simpa using (toState_one_local_large_slope (n := n))
  | succ m ih => rw [pow_succ, toState_mul, ih, pow_succ]

private theorem toState_C_local_large_slope {n : ℕ} (a : ℂ) :
    toState (MvPowerSeries.C a : FastSeries (n + 1)) =
      PowerSeries.C (MvPowerSeries.C a : FastSeries n) := by
  ext j d
  have hcf (s : FastSeries n) :
      cf s (Finsupp.equivFunOnFinite d) = MvPowerSeries.coeff d s := by simp [cf]
  rw [← hcf (PowerSeries.coeff j (toState (MvPowerSeries.C a : FastSeries (n + 1)))),
    ← hcf (PowerSeries.coeff j (PowerSeries.C (MvPowerSeries.C a : FastSeries n)))]
  rw [cf_toState_coeff_local, PowerSeries.coeff_C]
  by_cases hj : j = 0
  · subst j
    simp [cf_C_local_large_slope, append_one_eq_zero_iff_local_large_slope]
  · simp [cf_C_local_large_slope, append_one_eq_zero_iff_local_large_slope, hj,
      cf_zero_local_large_slope]

private theorem one_apply_local_large_slope {n : ℕ} (d : Fin n →₀ ℕ) :
    (1 : FastSeries n) d = if d = 0 then 1 else 0 := by
  classical
  change MvPowerSeries.coeff d (1 : MvPowerSeries (Fin n) ℂ) = _
  rw [MvPowerSeries.coeff_one]

private theorem coeff_joint_C_pow_state_local {n : ℕ} (a : ℂ)
    (s : FastSeries (n + 1)) (m : ℕ) (κ : Fin n → ℕ) (j : ℕ) :
    MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => j)))
        (MvPowerSeries.C a * s ^ m) =
      a * cf (PowerSeries.coeff j ((toState s) ^ m)) κ := by
  calc
    MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => j)))
        (MvPowerSeries.C a * s ^ m) =
      cf (MvPowerSeries.C a * s ^ m) (Fin.append κ (fun _ : Fin 1 => j)) := rfl
    _ = cf (PowerSeries.coeff j (toState (MvPowerSeries.C a * s ^ m))) κ :=
      (cf_toState_coeff_local _ _ _).symm
    _ = a * cf (PowerSeries.coeff j ((toState s) ^ m)) κ := by
      rw [toState_mul, toState_C_local_large_slope, toState_pow_local_large_slope,
        PowerSeries.coeff_C_mul]
      simp [cf, MvPowerSeries.coeff_C_mul]

private theorem fastInputUnit_taylor_large_slope (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension} (hη : ‖η - complexify S.parameterCenter‖ <
      S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
      (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖)
    (κ : MixedFastIndex S) (hκ : additiveFastDegree κ ≤ D) (j : ℕ) :
    iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) (c, 0, η) v κ) 0 /
        (j.factorial : ℂ) =
      cf (PowerSeries.coeff j (inputUnitSer S (c, 0, η))) κ := by
  let x : MixedChartParameter S := (c, 0, η)
  let U : Set ℂ := {0}
  let A : MixedFastIndex S → ℂ → ℂ := fun μ v => if μ ≤ κ then fastInputLog S μ (x, v) else 0
  let jointA : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ξ =>
    if jointFront S ξ ≤ κ then
      fastInputCoeff S x.1 x.2.2 (jointFront S ξ) (jointLast S ξ) else 0
  let Pwr : ℕ → MixedFastIndex S → ℂ → ℂ := fun m μ v =>
    cf ((ser (fun ν => A ν v)) ^ m) μ
  let Jtr : FastSeries (S.left.count + S.right.count + 1) := ser jointA
  let J : FastSeries (S.left.count + S.right.count + 1) := ser (jointInputArray S x)
  have hUzero : (0 : ℂ) ∈ U := by simp [U]
  have hzero (v : ℂ) : A 0 v = 0 := by
    simp [A, fastInputLog, fastInputCoeff_zero]
  have hfastZero (v : ℂ) : MvPowerSeries.constantCoeff (ser (fun ν => A ν v)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change A 0 v = 0
    exact hzero v
  have hJzero : MvPowerSeries.constantCoeff Jtr = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change jointA (Finsupp.equivFunOnFinite
      (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ)) = 0
    have hξ : Finsupp.equivFunOnFinite
        (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ) =
          (0 : Fin (S.left.count + S.right.count + 1) → ℕ) :=
      equivFunOnFinite_zero_local_large_slope
    rw [hξ]
    have hfront : jointFront S (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
      funext i
      rfl
    have hlast : jointLast S (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
      simp [jointLast]
    simp [jointA, hfront, hlast, fastInputCoeff_zero]
  have hAOn : ∀ μ, AnalyticOnNhd ℂ (A μ) U := by
    intro μ v hv
    have hv0 : v = 0 := by simpa [U] using hv
    subst v
    by_cases hμ : μ ≤ κ
    · have hμD : additiveFastDegree μ ≤ D :=
        (additiveFastDegree_mono_local hμ).trans hκ
      simpa [A, hμ] using
        (fastInputLog_taylorData_large_slope S h hη hD hbig μ hμD).1
    · simpa [A, hμ] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
  have hAanalytic (μ : MixedFastIndex S) : AnalyticAt ℂ (A μ) 0 := hAOn μ 0 hUzero
  have hTaylorA : taylorSeries A = toState Jtr := by
    ext m d
    let μ : MixedFastIndex S := Finsupp.equivFunOnFinite d
    simp only [taylorSeries, PowerSeries.coeff_mk, toState, jser, cf, ser,
      MvPowerSeries.coeff_apply]
    change iteratedDeriv m (A μ) 0 / (m.factorial : ℂ) =
      jointA (Fin.append μ (fun _ : Fin 1 => m))
    by_cases hμ : μ ≤ κ
    · have hμD : additiveFastDegree μ ≤ D :=
        (additiveFastDegree_mono_local hμ).trans hκ
      have hcoeff :=
        (fastInputLog_taylorData_large_slope S h hη hD hbig μ hμD).2 m
      simpa [A, jointA, hμ, jointFront_append, jointLast_append] using hcoeff
    · simp [A, jointA, hμ, jointFront_append]
  have hExpTaylor :
      (fun m => iteratedDeriv m Complex.exp 0 / (m.factorial : ℂ)) = expCoeff := by
    funext m
    simp [expCoeff, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  have hLogZero (v : ℂ) : fastInputLog S 0 (x, v) = 0 := by
    simpa [A] using hzero v
  have hLogSeriesZero (v : ℂ) :
      MvPowerSeries.constantCoeff (ser (fun μ => fastInputLog S μ (x, v))) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change fastInputLog S 0 (x, v) = 0
    exact hLogZero v
  have hLogAgree (v : ℂ) : ∀ μ, μ ≤ κ →
      cf (ser (fun ν => fastInputLog S ν (x, v))) μ =
        cf (ser (fun ν => A ν v)) μ := by
    intro μ hμ
    rw [cf_ser, cf_ser]
    simp [A, hμ]
  have hUnitEq (v : ℂ) :
      mixedInputUnit (fastInputLog S) x v κ =
        cf (scomp expCoeff (ser (fun μ => A μ v))) κ := by
    unfold mixedInputUnit
    calc
      mixedCoefficientAnalytic Complex.exp (fun μ => fastInputLog S μ (x, v)) κ =
          cf (scomp expCoeff
            (ser (fun μ => fastInputLog S μ (x, v)) - MvPowerSeries.C 0)) κ := by
            rw [mixedCoefficientAnalytic_eq_cf, hLogZero v, hExpTaylor]
      _ = cf (scomp expCoeff (ser (fun μ => fastInputLog S μ (x, v)))) κ := by simp
      _ = cf (scomp expCoeff (ser (fun μ => A μ v))) κ :=
            cf_scomp_congr_local_large_slope expCoeff (hLogSeriesZero v)
              (hfastZero v) (hLogAgree v)
  have hPowSucc (m : ℕ) (μ : MixedFastIndex S) (v : ℂ) :
      Pwr (m + 1) μ v =
        mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
    let ψ := ser (fun ν => A ν v)
    have hser : ser (fun ν => cf (ψ ^ m) ν) = ψ ^ m :=
      ser_cf_local_large_slope (ψ ^ m)
    change cf (ψ ^ (m + 1)) μ = _
    rw [pow_succ, ← hser]
    exact (mixedCoefficientProduct_eq_cf _ _ μ).symm
  have hPowOn : ∀ m μ, AnalyticOnNhd ℂ (Pwr m μ) U := by
    intro m
    induction m with
    | zero => intro μ; exact analyticOnNhd_const
    | succ m ih =>
        intro μ
        have heq : Pwr (m + 1) μ =
            fun v => mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
          funext v
          exact hPowSucc m μ v
        rw [heq]
        apply analyticOnNhd_mixedCoefficientProduct
        · intro ν hν
          exact ih ν
        · intro ν hν
          exact hAOn ν
  have hPowTaylor : ∀ m, taylorSeries (Pwr m) = (taylorSeries A) ^ m := by
    intro m
    induction m with
    | zero =>
        ext q d
        by_cases hq : q = 0
        · subst q
          have hindex : Finsupp.equivFunOnFinite d = 0 ↔ d = 0 := by
            constructor
            · intro hd
              have hd' : Finsupp.equivFunOnFinite d =
                  Finsupp.equivFunOnFinite (0 : Fin (S.left.count + S.right.count) →₀ ℕ) := by
                simpa [equivFunOnFinite_zero_local_large_slope] using hd
              exact Finsupp.equivFunOnFinite.injective hd'
            · intro hd
              subst d
              simp [equivFunOnFinite_zero_local_large_slope]
          simp [Pwr, taylorSeries, cf_one, PowerSeries.coeff_one,
            MvPowerSeries.coeff_one, MvPowerSeries.coeff_apply, ser, hindex]
          rw [one_apply_local_large_slope]
        · simp [Pwr, taylorSeries, hq, iteratedDeriv_const, PowerSeries.coeff_one,
            MvPowerSeries.coeff_apply, ser]
          rfl
    | succ m ih =>
        have heq : Pwr (m + 1) =
            fun μ v => mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
          funext μ v
          exact hPowSucc m μ v
        rw [heq, taylorSeries_product]
        · rw [ih, pow_succ]
        · intro μ
          exact hPowOn m μ 0 hUzero
        · intro μ
          exact hAOn μ 0 hUzero
  have hUnitPoly (v : ℂ) :
      mixedInputUnit (fastInputLog S) x v κ =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1), expCoeff m * Pwr m κ v := by
    rw [hUnitEq v]
    change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
      (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m))
        (ser (fun μ => A μ v))) = _
    rw [coeff_vcomp_of_le (hφ := hfastZero v)
      (D := additiveFastDegree κ) (hD := by rfl)]
    simp [Pwr, PowerSeries.coeff_mk, MvPowerSeries.coeff_C_mul, cf]
  have hUnitFun :
      (fun v => mixedInputUnit (fastInputLog S) x v κ) =
        fun v => ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * Pwr m κ v := by
    funext v
    exact hUnitPoly v
  have hUnitTaylor :
      iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 /
          (j.factorial : ℂ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * (iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ)) := by
    rw [hUnitFun, iteratedDeriv_fun_sum]
    · simp_rw [iteratedDeriv_const_mul_field]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    · intro m hm
      have han : AnalyticAt ℂ (Pwr m κ) 0 := hPowOn m κ 0 hUzero
      have hcont : ContDiffAt ℂ j (Pwr m κ) 0 := AnalyticAt.contDiffAt han
      have hconst : ContDiffAt ℂ j (fun _ : ℂ => expCoeff m) 0 := by fun_prop
      simpa using hconst.mul hcont
  have hPowCoeff (m : ℕ) :
      iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) =
        cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by
    calc
      _ = cf (PowerSeries.coeff j (taylorSeries (Pwr m))) κ := by
        simp [taylorSeries, PowerSeries.coeff_mk, cf_ser]
      _ = cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by rw [hPowTaylor m]
  let ξ := Fin.append κ (fun _ : Fin 1 => j)
  let d := Finsupp.equivFunOnFinite.symm ξ
  have hdegree : additiveFastDegree ξ = additiveFastDegree κ + j := by
    simp [ξ, additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hd : (⇑d : Fin (S.left.count + S.right.count + 1) → ℕ) = ξ := by
    funext i
    simp [d]
  have hDξ : additiveFastDegree (⇑d) ≤ additiveFastDegree κ + j := by
    rw [hd]
    exact hdegree.le
  have hRhsExpand :
      cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ =
        ∑ m ∈ Finset.range (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
    rw [cf_toState_coeff_local]
    change MvPowerSeries.coeff d
      (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m)) Jtr) = _
    rw [coeff_vcomp_of_le (hφ := hJzero) (D := additiveFastDegree κ + j) (hD := hDξ)]
    simp only [PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro m hm
    simpa [d, ξ] using coeff_joint_C_pow_state_local (expCoeff m) Jtr m κ j
  have hPowZero (m : ℕ) (hm : additiveFastDegree κ < m) : Pwr m κ = 0 := by
    funext v
    exact cf_pow_eq_zero_of_degree_lt_local (hfastZero v) hm
  have hCoeffZero (m : ℕ) (hm : additiveFastDegree κ < m) :
      cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ = 0 := by
    rw [← hTaylorA, ← hPowTaylor m]
    simp only [taylorSeries, PowerSeries.coeff_mk, cf_ser]
    change iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) = 0
    rw [hPowZero m hm]
    simp
  have hTrim :
      (∑ m ∈ Finset.range (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun m => expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ)
      (show additiveFastDegree κ + 1 ≤ additiveFastDegree κ + j + 1 by omega)
    have hIco :
        (∑ m ∈ Finset.Ico (additiveFastDegree κ + 1) (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hmκ : additiveFastDegree κ < m :=
        Nat.lt_of_succ_le (Finset.mem_Ico.mp hm).1
      simp [hCoeffZero m hmκ]
    calc
      _ =
        (∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) +
          (∑ m ∈ Finset.Ico (additiveFastDegree κ + 1)
            (additiveFastDegree κ + j + 1),
            expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) := hsplit.symm
      _ = _ := by rw [hIco, add_zero]
  have hJzeroFull : MvPowerSeries.constantCoeff J = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change jointInputArray S x (Finsupp.equivFunOnFinite
      (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ)) = 0
    have hξ : Finsupp.equivFunOnFinite
        (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ) =
          (0 : Fin (S.left.count + S.right.count + 1) → ℕ) :=
      equivFunOnFinite_zero_local_large_slope
    rw [hξ]
    have hfront : jointFront S (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
      funext i
      rfl
    have hlast : jointLast S (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
      simp [jointLast]
    simp [jointInputArray, hfront, hlast, fastInputCoeff_zero]
  have hJagree (ξ' : Fin (S.left.count + S.right.count + 1) → ℕ)
      (hξ' : ξ' ≤ ξ) : cf J ξ' = cf Jtr ξ' := by
    rw [cf_ser, cf_ser]
    have hfront : jointFront S ξ' ≤ κ := by
      calc
        jointFront S ξ' ≤ jointFront S ξ := fun i => hξ' (Fin.castAdd 1 i)
        _ = κ := jointFront_append S κ j
    simp [J, Jtr, jointA, jointInputArray, hfront]
  have hActual :
      cf (PowerSeries.coeff j (inputUnitSer S x)) κ =
        cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ := by
    rw [inputUnitSer, cf_toState_coeff_local, cf_toState_coeff_local]
    exact cf_scomp_congr_local_large_slope expCoeff hJzeroFull hJzero (κ := ξ) hJagree
  calc
    iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 /
        (j.factorial : ℂ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by
            rw [hUnitTaylor]
            apply Finset.sum_congr rfl
            intro m hm
            rw [hPowCoeff]
    _ = ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
            rw [hTaylorA]
    _ = cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ := by
            rw [hRhsExpand, hTrim]
    _ = cf (PowerSeries.coeff j (inputUnitSer S x)) κ := hActual.symm

private theorem fastInputGraph_agree_large_slope_local (S : MixedSpec)
    (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension} (hη :
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
      (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖) :
    AgreeOn (degLE Set.univ D) (ser (fastInputGraph S (c, 0, η)))
      (vcomp (inputUnitSer S (c, 0, η)) (graphSer S (c, 0, η))) := by
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let x : MixedChartParameter S := (c, 0, η)
  have hT : IsLowerSet T := isLowerSet_degLE
    (by intro μ ν hνμ hμ; trivial) D
  have hφ0 : (fun ν => fastGraph S ν x) 0 = 0 := fastGraph_zero x
  intro μ hμ
  rw [cf_ser]
  unfold fastInputGraph
  rw [mixedStateComposition_eq_cf S _ (φ := fun ν => fastGraph S ν x) hφ0 μ]
  refine AgreeOn.vcomp hT (fun m κ hκ => ?_) (AgreeOn.refl T _) μ hμ
  rw [taylorSeries, PowerSeries.coeff_mk, cf_ser]
  exact fastInputUnit_taylor_large_slope S h hη hD hbig κ hκ.2 m

private theorem cf_zero_constantCoeff_local {n : ℕ} (s : FastSeries n) :
    cf s 0 = MvPowerSeries.constantCoeff s := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [cf, equivFunOnFinite_symm_zero_local_large_slope]

private theorem constantCoeff_scomp_exp_local {n : ℕ} {ψ : FastSeries n}
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0) :
    MvPowerSeries.constantCoeff (scomp expCoeff ψ) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
    (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m)) ψ) = 1
  rw [coeff_vcomp_of_le (hφ := hψ0) (d := 0) (D := 0)
    (hD := by simp [additiveFastDegree])]
  simp [PowerSeries.coeff_mk, expCoeff]

private theorem fastLinearDefect_exp_agree_large_slope_local (S : MixedSpec)
    (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension} (hη :
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbigGraph : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) /
      S.stateRadius ≤ ‖c‖)
    (hbigInput : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
      (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖) :
    AgreeOn (degLE Set.univ D) (ser (fastLinearDefect S (c, 0, η)))
      (scomp expCoeff
        (vcomp (inputSer S (c, 0, η)) (graphSer S (c, 0, η)) +
          ser (fastLinearLog S (c, 0, η)))) := by
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let x : MixedChartParameter S := (c, 0, η)
  let φ : FastSeries (S.left.count + S.right.count) := graphSer S x
  let Hφ : FastSeries (S.left.count + S.right.count) := vcomp (inputSer S x) φ
  let L : FastSeries (S.left.count + S.right.count) := ser (fastLinearLog S x)
  let ψ : FastSeries (S.left.count + S.right.count) := Hφ + L
  let U : FastSeries (S.left.count + S.right.count) := vcomp (inputUnitSer S x) φ
  let E : FastSeries (S.left.count + S.right.count) := ser (fastLinearSeed S x)
  let A : FastSeries (S.left.count + S.right.count) := ser (fastLinearDefect S x)
  let V : FastSeries (S.left.count + S.right.count) := scomp expCoeff ψ
  have hT : IsLowerSet T := isLowerSet_degLE
    (by intro μ ν hνμ hμ; trivial) D
  have hφ0 : MvPowerSeries.constantCoeff φ = 0 := by
    simpa [φ] using constantCoeff_graphSer S x
  have hGraphUnit := fastInputGraph_agree_large_slope_local S h hη hD hbigInput
  have hDefectProduct : AgreeOn T A (U * E) := by
    intro μ hμ
    rw [cf_ser, fastLinearDefect, mixedCoefficientProduct_eq_cf]
    exact (AgreeOn.mul hT hGraphUnit (AgreeOn.refl T E) μ hμ)
  have hInputConst : MvPowerSeries.constantCoeff (PowerSeries.coeff 0 (inputSer S x)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change cf (PowerSeries.coeff 0 (inputSer S x)) 0 = 0
    rw [cf_inputSer]
    exact fastInputCoeff_zero c η 0
  have hInputConst' : MvPowerSeries.constantCoeff
      (PowerSeries.constantCoeff (inputSer S x)) = 0 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hInputConst
  have hHφ0 : MvPowerSeries.constantCoeff Hφ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.coeff (0 : Fin (S.left.count + S.right.count) →₀ ℕ)
      (vcomp (inputSer S x) φ) = 0
    rw [coeff_vcomp_of_le (hφ := hφ0) (d := 0) (D := 0)
      (hD := by simp [additiveFastDegree])]
    simp [PowerSeries.coeff_mk, hInputConst']
  have hL0 : MvPowerSeries.constantCoeff L = 0 := by
    simpa [L] using constantCoeff_linearLog S x
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := by
    simp [ψ, hHφ0, hL0]
  have hA0 : MvPowerSeries.constantCoeff A = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [A, ser, MvPowerSeries.coeff_apply] using fastLinearDefect_zero S x
  have hV0 : MvPowerSeries.constantCoeff V = 1 := by
    simpa [V] using constantCoeff_scomp_exp_local hψ0
  have hAode (w : MixedFastIndex S → ℂ) (hw : IsAddWeight w) :
      AgreeOn T (wderiv w A) (A * wderiv w ψ) := by
    have hUode : wderiv w U = U * wderiv w Hφ := by
      simpa [U, Hφ, φ] using wderiv_inputUnit_vcomp_weight_local S x hw hφ0
    have hEode : wderiv w E = E * wderiv w L := by
      change wderiv w (ser (fastLinearSeed S x)) =
        ser (fastLinearSeed S x) * wderiv w (ser (fastLinearLog S x))
      rw [fastLinearSeed_ser]
      simpa [expCoeff] using wderiv_expSeries hw (constantCoeff_linearLog S x)
    have hψderiv : wderiv w ψ = wderiv w Hφ + wderiv w L := by
      change wderiv w (Hφ + L) = wderiv w Hφ + wderiv w L
      ext d
      change w (Finsupp.equivFunOnFinite d) * (Hφ d + L d) =
        w (Finsupp.equivFunOnFinite d) * Hφ d +
          w (Finsupp.equivFunOnFinite d) * L d
      ring
    have hproductOde : wderiv w (U * E) = (U * E) * wderiv w ψ := by
      rw [wderiv_mul hw, hUode, hEode, hψderiv]
      ring
    have hstep := (AgreeOn.wderiv w hDefectProduct).trans
      (AgreeOn.of_eq hproductOde)
    have hreplace := hDefectProduct.mul hT (AgreeOn.refl T (wderiv w ψ))
    exact hstep.trans hreplace.symm
  have hVode (w : MixedFastIndex S → ℂ) (hw : IsAddWeight w) :
      wderiv w V = V * wderiv w ψ := by
    change wderiv w (scomp (fun j => 1 / (j.factorial : ℂ)) ψ) =
      scomp (fun j => 1 / (j.factorial : ℂ)) ψ * wderiv w ψ
    exact wderiv_expSeries hw hψ0
  have hQ0 (w : MixedFastIndex S → ℂ) (hw : IsAddWeight w) :
      cf (wderiv w ψ) 0 = 0 := by
    rw [cf_wderiv, cf_zero_constantCoeff_local]
    simp [IsAddWeight.zero hw]
  have hAconst : cf A 0 = 1 := by
    rw [cf_zero_constantCoeff_local]
    exact hA0
  have hVconst : cf V 0 = 1 := by
    rw [cf_zero_constantCoeff_local]
    exact hV0
  have hcoeff : ∀ d, d ≤ D → ∀ μ : MixedFastIndex S,
      additiveFastDegree μ ≤ d → cf A μ = cf V μ := by
    intro d
    induction d with
    | zero =>
        intro hd μ hμ
        have hμ0 : μ = 0 := by
          funext i
          have hsum : additiveFastDegree μ = 0 := Nat.le_zero.mp hμ
          exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
        subst μ
        exact hAconst.trans hVconst.symm
    | succ d ih =>
        intro hd μ hμ
        by_cases hμsmall : additiveFastDegree μ ≤ d
        · exact ih (by omega) μ hμsmall
        · have hdegree : additiveFastDegree μ = d + 1 := by omega
          have hμne : μ ≠ 0 := by
            intro hzero
            subst μ
            have hdeg0 : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
              simp [additiveFastDegree]
            rw [hdeg0] at hdegree
            omega
          obtain ⟨i, hi⟩ : ∃ i : Fin (S.left.count + S.right.count), μ i ≠ 0 := by
            by_contra hn
            apply hμne
            funext i
            exact Nat.eq_zero_of_not_pos (fun hp => hn ⟨i, ne_of_gt hp⟩)
          let w : MixedFastIndex S → ℂ := fun ν => (ν i : ℂ)
          have hw : IsAddWeight w := coordinateWeight_local i
          have hμT : μ ∈ T := ⟨by trivial, le_trans hμ hd⟩
          have hodeA := hAode w hw μ hμT
          have hodeV := hVode w hw
          have hodeVμ := congrArg (fun s : FastSeries (S.left.count + S.right.count) =>
            cf s μ) hodeV
          rw [cf_wderiv] at hodeA hodeVμ
          have hq0 : cf (wderiv w ψ) 0 = 0 := hQ0 w hw
          have hprod : cf (A * wderiv w ψ) μ = cf (V * wderiv w ψ) μ := by
            have hAprod : cf (A * wderiv w ψ) μ =
                mixedCoefficientProduct (fun ν => cf (wderiv w ψ) ν) (fun ν => cf A ν) μ := by
              rw [mul_comm A (wderiv w ψ), ← ser_cf_local_large_slope A,
                ← ser_cf_local_large_slope (wderiv w ψ)]
              exact (mixedCoefficientProduct_eq_cf _ _ μ).symm
            have hVprod : cf (V * wderiv w ψ) μ =
                mixedCoefficientProduct (fun ν => cf (wderiv w ψ) ν) (fun ν => cf V ν) μ := by
              rw [mul_comm V (wderiv w ψ), ← ser_cf_local_large_slope V,
                ← ser_cf_local_large_slope (wderiv w ψ)]
              exact (mixedCoefficientProduct_eq_cf _ _ μ).symm
            rw [hAprod, hVprod]
            apply mixedCoefficientProduct_congr_right
            intro ν hν hq
            by_cases hνμ : ν = μ
            · subst ν
              have hsub : μ - μ = 0 := by ext j; simp
              rw [hsub] at hq
              exact False.elim (hq hq0)
            · have hcoord : ∃ j, ν j < μ j := by
                by_contra hn
                apply hνμ
                funext j
                exact le_antisymm (hν j) (le_of_not_gt (fun hj => hn ⟨j, hj⟩))
              obtain ⟨j, hj⟩ := hcoord
              have hstrict : additiveFastDegree ν < additiveFastDegree μ := by
                unfold additiveFastDegree
                apply Finset.sum_lt_sum
                · intro j hjmem
                  exact hν j
                · exact ⟨j, Finset.mem_univ j, hj⟩
              exact ih (by omega) ν (by omega)
          have hscalar : (μ i : ℂ) * cf A μ = (μ i : ℂ) * cf V μ := by
            calc
              _ = cf (A * wderiv w ψ) μ := hodeA
              _ = cf (V * wderiv w ψ) μ := hprod
              _ = _ := hodeVμ.symm
          have hcast : (μ i : ℂ) ≠ 0 := by exact_mod_cast hi
          exact mul_left_cancel₀ hcast hscalar
  intro μ hμ
  have hdegree : additiveFastDegree μ ≤ D := hμ.2
  have hcoeff' := hcoeff D le_rfl μ hdegree
  simpa [A, V, ψ, Hφ, L, φ, x] using hcoeff'

private theorem snorm_inputSer_row_succ_le_local (S : MixedSpec)
    (x : MixedChartParameter S) (T : Set (MixedFastIndex S)) (w : ℝ≥0) (m : ℕ) :
    snorm T w (PowerSeries.coeff (m + 1) (inputSer S x)) ≤
      snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) := by
  have hcoeff : ∀ μ ∈ T,
      ‖cf (PowerSeries.coeff (m + 1) (inputSer S x)) μ‖ ≤
        1 * ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ‖ := by
    intro μ hμ
    rw [cf_inputSer, cf_derivative_inputSer, norm_mul]
    have hnorm : ‖(m : ℂ) + 1‖ = (m + 1 : ℝ) := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast
      ring
    rw [hnorm]
    have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith [norm_nonneg (fastInputCoeff S x.1 x.2.2 μ (m + 1))]
  simpa using (snorm_le_of_coeff_le (T := T) (w := w)
    (s := PowerSeries.coeff (m + 1) (inputSer S x))
    (t := PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) (K := 1) hcoeff)

private theorem snorm_inputSer_vcomp_tail_le_local (S : MixedSpec)
    (x : MixedChartParameter S) (T : Set (MixedFastIndex S))
    (hT : IsLowerSet T) (w r : ℝ≥0) {φ : FastSeries (S.left.count + S.right.count)}
    (hφ : snorm T w φ ≤ (r : ℝ≥0∞))
    (hderiv : jnorm T w r (PowerSeries.derivative (inputSer S x)) ≤ 1) :
    snorm T w (vcomp (inputSer S x) φ - PowerSeries.coeff 0 (inputSer S x)) ≤
      snorm T w φ := by
  let p : ℝ≥0∞ := snorm T w φ
  have hpr : p ≤ (r : ℝ≥0∞) := by simpa [p] using hφ
  have hsum :
      (∑' m : ℕ,
        snorm T w (PowerSeries.coeff (m + 1) (inputSer S x)) * p ^ (m + 1)) ≤
        p * jnorm T w r (PowerSeries.derivative (inputSer S x)) := by
    calc
      _ ≤ ∑' m : ℕ,
          snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
            p ^ (m + 1) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        exact mul_le_mul_of_nonneg_right
          (snorm_inputSer_row_succ_le_local S x T w m) (by positivity)
      _ ≤ ∑' m : ℕ,
          p * (snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
            (r : ℝ≥0∞) ^ m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        have hpows : p ^ m ≤ (r : ℝ≥0∞) ^ m := pow_le_pow_left' hpr m
        have hrowmul :
            snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) * p ^ m ≤
              snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
                (r : ℝ≥0∞) ^ m :=
          mul_le_mul_of_nonneg_left hpows (by positivity)
        calc
          _ = p * (snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
                p ^ m) := by rw [pow_succ]; ring
          _ ≤ p * (snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
                (r : ℝ≥0∞) ^ m) := mul_le_mul_of_nonneg_left hrowmul (by positivity)
          _ = _ := by ring
      _ = p * jnorm T w r (PowerSeries.derivative (inputSer S x)) := by
        rw [ENNReal.tsum_mul_left]
        rfl
  calc
    _ ≤ ∑' m : ℕ,
        snorm T w (PowerSeries.coeff (m + 1) (inputSer S x)) * p ^ (m + 1) :=
      snorm_vcomp_sub_le hT w (inputSer S x) φ
    _ ≤ p * jnorm T w r (PowerSeries.derivative (inputSer S x)) := hsum
    _ ≤ p := by
      calc
        _ ≤ p * 1 := by gcongr
        _ = p := mul_one _
    _ = snorm T w φ := rfl

private theorem snorm_vcomp_le_jnorm_local {n : ℕ} {T : Set (Fin n → ℕ)}
    (hT : IsLowerSet T) (w r : ℝ≥0) (f : StateSeries n) (φ : FastSeries n)
    (hφ : snorm T w φ ≤ (r : ℝ≥0∞)) :
    snorm T w (vcomp f φ) ≤ jnorm T w r f := by
  calc
    _ ≤ ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * snorm T w φ ^ m :=
      snorm_vcomp_le hT w f φ
    _ ≤ ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hφ m) (by positivity)
    _ = jnorm T w r f := rfl

private theorem snorm_scomp_exp_le_local {n : ℕ} {T : Set (Fin n → ℕ)}
    (hT : IsLowerSet T) (w : ℝ≥0) {ψ : FastSeries n} {M : ℝ}
    (hM : 0 ≤ M) (hψ : snorm T w ψ ≤ ENNReal.ofReal M) :
    snorm T w (scomp expCoeff ψ) ≤
      ENNReal.ofReal (∑' m : ℕ, M ^ m / (m.factorial : ℝ)) := by
  let f : StateSeries n := PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m)
  have hcoef (m : ℕ) :
      snorm T w (PowerSeries.coeff m f) ≤ ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
    have hnorm : (‖expCoeff m‖₊ : ℝ) ≤ 1 / (m.factorial : ℝ) := by
      simp [expCoeff, Complex.norm_natCast]
    have hnorm' : (‖expCoeff m‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
      calc
        _ = ENNReal.ofReal (‖expCoeff m‖₊ : ℝ) := by
          rw [← ENNReal.ofReal_coe_nnreal]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hnorm
    calc
      _ = snorm T w (MvPowerSeries.C (expCoeff m)) := by simp [f]
      _ ≤ (‖expCoeff m‖₊ : ℝ≥0∞) := snorm_C_le T w (expCoeff m)
      _ ≤ _ := hnorm'
  have hpow (m : ℕ) :
      snorm T w ψ ^ m ≤ ENNReal.ofReal (M ^ m) := by
    calc
      _ ≤ (ENNReal.ofReal M) ^ m := pow_le_pow_left' hψ m
      _ = ENNReal.ofReal (M ^ m) := by rw [ENNReal.ofReal_pow hM]
  have hterm (m : ℕ) :
      snorm T w (PowerSeries.coeff m f) * snorm T w ψ ^ m ≤
        ENNReal.ofReal (M ^ m / (m.factorial : ℝ)) := by
    calc
      _ ≤ ENNReal.ofReal (1 / (m.factorial : ℝ)) * ENNReal.ofReal (M ^ m) :=
        mul_le_mul (hcoef m) (hpow m) (by positivity) (by positivity)
      _ = ENNReal.ofReal (M ^ m / (m.factorial : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hsum := Real.summable_pow_div_factorial M
  calc
    _ ≤ ∑' m : ℕ,
        snorm T w (PowerSeries.coeff m f) * snorm T w ψ ^ m := snorm_vcomp_le hT w f ψ
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (M ^ m / (m.factorial : ℝ)) :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, M ^ m / (m.factorial : ℝ)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]

private theorem stateWeightEighth_local (S : MixedSpec) :
    ((2 / S.stateRadius).toNNReal : ℝ≥0∞) *
        ((S.stateRadius / 8).toNNReal : ℝ≥0∞) = 1 / 4 := by
  have hNN : (2 / S.stateRadius).toNNReal * (S.stateRadius / 8).toNNReal =
      (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul,
      Real.coe_toNNReal _ (div_nonneg (by norm_num) S.stateRadius_positive.le),
      Real.coe_toNNReal _ (div_nonneg S.stateRadius_positive.le (by norm_num))]
    field_simp [ne_of_gt S.stateRadius_positive]
    norm_num
  calc
    _ = (((2 / S.stateRadius).toNNReal * (S.stateRadius / 8).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      simp [ENNReal.coe_mul]
    _ = (1 / 4 : ℝ≥0∞) := by
      calc
        _ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
          congrArg (fun q : ℝ≥0 => (q : ℝ≥0∞)) hNN
        _ = _ := by norm_num

private theorem ennreal_two_mul_quarter_local :
    (2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 1 / 2 := by
  have hhalf : (1 : ℝ≥0∞) / 2 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)).symm
  have hquarter : (1 : ℝ≥0∞) / 4 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)).symm
  calc
    (2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) =
        ((2 : ℝ≥0) : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_two, hquarter]
    _ = (((2 : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_mul]
    _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by congr 1; norm_num
    _ = (1 : ℝ≥0∞) / 2 := hhalf.symm
    _ = (1 / 2 : ℝ≥0∞) := rfl

private theorem ennreal_two_mul_half_local :
    (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 : ℝ≥0∞) / (2 : ℝ≥0∞) :=
    ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)
  calc
    (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) =
        ((2 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_two]
          rw [hhalf]
          rw [← ENNReal.coe_two]
    _ = (((2 : ℝ≥0) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_mul]
    _ = (1 : ℝ≥0∞) := by congr 1; norm_num

private theorem snorm_balancedReciprocal_sub_le_local (S : MixedSpec)
    (x : MixedChartParameter S) (T : Set (MixedFastIndex S)) (w : ℝ≥0) :
    snorm T w (ser (fastBalancedReciprocal S x) - 1) ≤
      snorm T w
        (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastLinearDefect S x)) - 1) := by
  have hcoef : ∀ μ ∈ T,
      ‖cf (ser (fastBalancedReciprocal S x) - 1) μ‖ ≤
        1 * ‖cf (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
          (fastLinearDefect S x)) - 1) μ‖ := by
    intro μ hμ
    rw [cf_sub', cf_sub', cf_ser, cf_ser]
    by_cases hbal : mixedChartImbalance S μ = 0
    · have hrec : fastBalancedReciprocal S x μ =
          mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastLinearDefect S x) μ := by
        simp [fastBalancedReciprocal, hbal]
      rw [hrec]
      have hnormEq :
          ‖mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastLinearDefect S x) μ -
              cf (1 : FastSeries (S.left.count + S.right.count)) μ‖ =
            1 * ‖mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
              (fastLinearDefect S x) μ -
                cf (1 : FastSeries (S.left.count + S.right.count)) μ‖ := by
        simp
      exact hnormEq.le
    · have hμ0 : μ ≠ 0 := by
        intro hzero
        subst μ
        exact hbal mixedChartImbalance_zero
      have hrec : fastBalancedReciprocal S x μ = 0 := by
        simp [fastBalancedReciprocal, hbal]
      have hone : cf (1 : FastSeries _) μ = 0 := by simp [cf_one, hμ0]
      rw [hrec, hone]
      simp
  simpa using (snorm_le_of_coeff_le (T := T) (w := w)
    (s := ser (fastBalancedReciprocal S x) - 1)
    (t := ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastLinearDefect S x)) - 1)
    (K := 1) hcoef)

private theorem snorm_summed_log_le_graph_local (S : MixedSpec)
    (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension} (hη :
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) /
      S.stateRadius ≤ ‖c‖)
    (hbigInput : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
      (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖)
    (w r : ℝ≥0)
    (hφ : snorm (degLE Set.univ D) w (graphSer S (c, 0, η)) ≤ (r : ℝ≥0∞))
    (hderiv : jnorm (degLE Set.univ D) w r
      (PowerSeries.derivative (inputSer S (c, 0, η))) ≤ 1) :
    snorm (degLE Set.univ D) w
      (vcomp (inputSer S (c, 0, η)) (graphSer S (c, 0, η)) +
        ser (fastLinearLog S (c, 0, η))) ≤ snorm (degLE Set.univ D) w (graphSer S (c, 0, η)) := by
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let x : MixedChartParameter S := (c, 0, η)
  let φ : FastSeries (S.left.count + S.right.count) := graphSer S x
  let Hφ : FastSeries (S.left.count + S.right.count) := vcomp (inputSer S x) φ
  let L : FastSeries (S.left.count + S.right.count) := ser (fastLinearLog S x)
  let ψ : FastSeries (S.left.count + S.right.count) := Hφ + L
  have hT : IsLowerSet T := isLowerSet_degLE
    (by intro μ ν hνμ hμ; trivial) D
  have hchain := fastInput_chain_large_slope_local S h hη hD hbig
  have hlog := fastLinearLog_wderiv_large_slope_local S h hη hD hbig
  have hBseries : ser (fastDerivComposition S x) =
      vcomp (PowerSeries.derivative (fieldSer S η)) φ := by
    apply ser_ext
    intro μ
    rw [cf_ser, fastDerivComposition_series S h x hη μ]
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hψderiv : wderiv (imbW S) ψ =
      wderiv (imbW S) Hφ + wderiv (imbW S) L := by
    change wderiv (imbW S) (Hφ + L) = _
    ext d
    change imbW S (Finsupp.equivFunOnFinite d) * (Hφ d + L d) =
      imbW S (Finsupp.equivFunOnFinite d) * Hφ d +
        imbW S (Finsupp.equivFunOnFinite d) * L d
    ring
  have hψw : AgreeOn T (wderiv (imbW S) ψ) 0 := by
    have hsum := hchain.add hlog
    have heq :
        (betaSer S x - vcomp (PowerSeries.derivative (fieldSer S η)) φ) +
            (ser (fastDerivComposition S x) - betaSer S x) = 0 := by
      rw [hBseries]
      ring
    exact (AgreeOn.of_eq hψderiv).trans (hsum.trans (AgreeOn.of_eq heq))
  have hbalanced (μ : MixedFastIndex S) (hμ : μ ∈ T)
      (hbal : mixedChartImbalance S μ = 0) :
      cf ψ μ = cf (vcomp (inputSer S x) φ - PowerSeries.coeff 0 (inputSer S x)) μ := by
    have hLμ : cf L μ = 0 := by
      simp [L, cf_ser, fastLinearLog, hbal]
    have hH0μ : cf (PowerSeries.coeff 0 (inputSer S x)) μ = 0 := by
      rw [cf_inputSer]
      exact fastInputCoeff_balanced_zero c η hbal
    have hH0μ' : cf (PowerSeries.constantCoeff (inputSer S x)) μ = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      exact hH0μ
    simp [ψ, Hφ, L, cf_add', cf_sub', hLμ, hH0μ']
  have hnonbalanced (μ : MixedFastIndex S) (hμ : μ ∈ T)
      (hbal : mixedChartImbalance S μ ≠ 0) : cf ψ μ = 0 := by
    have hz := hψw μ hμ
    rw [cf_wderiv] at hz
    have himb : imbW S μ ≠ 0 := by simpa [imbW] using hbal
    exact (mul_eq_zero.mp hz).resolve_left himb
  have htail := snorm_inputSer_vcomp_tail_le_local S x T hT w r hφ hderiv
  have hcoeffle := snorm_le_of_coeff_le (T := T) (w := w) (s := ψ)
    (t := vcomp (inputSer S x) φ - PowerSeries.coeff 0 (inputSer S x)) (K := 1) (by
      intro μ hμ
      by_cases hbal : mixedChartImbalance S μ = 0
      · rw [hbalanced μ hμ hbal]
        simp
      · rw [hnonbalanced μ hμ hbal]
        simp)
  have hcoeffle' : snorm T w ψ ≤
      snorm T w (vcomp (inputSer S x) φ - PowerSeries.coeff 0 (inputSer S x)) := by
    simpa using hcoeffle
  exact hcoeffle'.trans htail

/-- The constant coefficient of the series of a coefficient array is its value at zero. -/
private theorem constantCoeff_ser_local {n : ℕ} (a : (Fin n → ℕ) → ℂ) :
    MvPowerSeries.constantCoeff (ser a) = a 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

/-- A coefficient array with nonzero constant term has as right inverse the series of its
analytic reciprocal. -/
private theorem ser_mul_mixedInv_local {n : ℕ} (a : (Fin n → ℕ) → ℂ) (ha0 : a 0 ≠ 0) :
    ser a * ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) a) = 1 := by
  have hc : MvPowerSeries.constantCoeff (ser a) = a 0 := constantCoeff_ser_local a
  have hs : MvPowerSeries.constantCoeff (ser a) ≠ 0 := by
    rw [hc]
    exact ha0
  have hm := mul_scomp_inv hs
  rw [ser_mixedCoefficientAnalytic]
  rw [hc] at hm
  exact hm

/-- The value of an analytic operation at the zero index is the function at the constant term. -/
private theorem mixedCoefficientAnalytic_zero_fiberOneInv {n : ℕ} (f : ℂ → ℂ)
    (a : (Fin n → ℕ) → ℂ) :
    mixedCoefficientAnalytic f a (0 : Fin n → ℕ) = f (a 0) := by
  unfold mixedCoefficientAnalytic
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [hidx]
  simp [additiveFastDegree]

/-- Binomial identity: the coefficients `(-1)^j / j!` times `1 / j!` sum to the Kronecker delta. -/
private theorem exp_neg_antidiagonal_sum_local (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (1 / (p.1.factorial : ℂ)) * ((-1 : ℂ) ^ p.2 / (p.2.factorial : ℂ)) =
      if m = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (1 / (a.factorial : ℂ)) * ((-1 : ℂ) ^ b / (b.factorial : ℂ))) m]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (1 / (k.factorial : ℂ)) * ((-1 : ℂ) ^ (m - k) / ((m - k).factorial : ℂ)) =
          (1 / (m.factorial : ℂ)) * ((m.choose k : ℂ) * (-1 : ℂ) ^ (m - k)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
          (m.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hmk0 : ((m - k).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m - k)
      have hch0 : (m.choose k : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hkm).ne'
      rw [← hchoose]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin := add_pow (1 : ℂ) (-1 : ℂ) m
    have hsum : ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℂ) * (-1 : ℂ) ^ (m - k)) = 0 := by
      have h := hbin.symm
      simp only [one_pow, one_mul, add_neg_cancel, zero_pow hm.ne'] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum, mul_zero, if_neg hm.ne']

/-- The product of the exponential series and the series of `exp(-z)` is one. -/
private theorem exp_neg_mul_identity_local {n : ℕ} :
    (PowerSeries.mk fun m : ℕ => MvPowerSeries.C (1 / (m.factorial : ℂ)) : StateSeries n) *
        PowerSeries.mk (fun m : ℕ => MvPowerSeries.C ((-1 : ℂ) ^ m / (m.factorial : ℂ))) = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk, ← map_mul]
  rw [← map_sum, exp_neg_antidiagonal_sum_local m]
  split_ifs <;> simp

/-- The exponential of a fast series without constant term has the reciprocal `exp(-ψ)`. -/
private theorem fastLinearSeed_mul_neg_scomp_local (S : MixedSpec) (x : MixedChartParameter S) :
    ser (fastLinearSeed S x) *
        scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (ser (fastLinearLog S x)) = 0 := by
    rw [constantCoeff_ser_local]
    simp [fastLinearLog, mixedChartImbalance_zero]
  have hone : ∀ φ : FastSeries (S.left.count + S.right.count),
      vcomp (1 : StateSeries (S.left.count + S.right.count)) φ = 1 := fun φ => by
    have h := vcomp_C (1 : FastSeries (S.left.count + S.right.count)) φ
    rw [map_one] at h
    exact h
  rw [fastLinearSeed_ser]
  simp only [scomp]
  rw [← vcomp_mul h0, exp_neg_mul_identity_local, hone]

/-- The factorial-weighted scalar series of a small-norm argument has a norm bound. -/
private theorem snorm_scomp_factorial_le_local {n : ℕ} {T : Set (Fin n → ℕ)}
    (hT : IsLowerSet T) (w : ℝ≥0) (c : ℕ → ℂ)
    (hc : ∀ m : ℕ, ‖c m‖ ≤ 1 / (m.factorial : ℝ))
    {ψ : FastSeries n} {M : ℝ} (hM : 0 ≤ M) (hψ : snorm T w ψ ≤ ENNReal.ofReal M) :
    snorm T w (scomp c ψ) ≤ ENNReal.ofReal (∑' m : ℕ, M ^ m / (m.factorial : ℝ)) := by
  let f : StateSeries n := PowerSeries.mk fun m => MvPowerSeries.C (c m)
  have hcoef (m : ℕ) :
      snorm T w (PowerSeries.coeff m f) ≤ ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
    have hnorm : (‖c m‖₊ : ℝ) ≤ 1 / (m.factorial : ℝ) := by
      rw [coe_nnnorm]
      exact hc m
    have hnorm' : (‖c m‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
      calc
        _ = ENNReal.ofReal (‖c m‖₊ : ℝ) := by
          rw [← ENNReal.ofReal_coe_nnreal]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hnorm
    calc
      _ = snorm T w (MvPowerSeries.C (c m)) := by simp [f]
      _ ≤ (‖c m‖₊ : ℝ≥0∞) := snorm_C_le T w (c m)
      _ ≤ _ := hnorm'
  have hpow (m : ℕ) :
      snorm T w ψ ^ m ≤ ENNReal.ofReal (M ^ m) := by
    calc
      _ ≤ (ENNReal.ofReal M) ^ m := pow_le_pow_left' hψ m
      _ = ENNReal.ofReal (M ^ m) := by rw [ENNReal.ofReal_pow hM]
  have hterm (m : ℕ) :
      snorm T w (PowerSeries.coeff m f) * snorm T w ψ ^ m ≤
        ENNReal.ofReal (M ^ m / (m.factorial : ℝ)) := by
    calc
      _ ≤ ENNReal.ofReal (1 / (m.factorial : ℝ)) * ENNReal.ofReal (M ^ m) :=
        mul_le_mul (hcoef m) (hpow m) (by positivity) (by positivity)
      _ = ENNReal.ofReal (M ^ m / (m.factorial : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hsum := Real.summable_pow_div_factorial M
  calc
    _ ≤ ∑' m : ℕ,
        snorm T w (PowerSeries.coeff m f) * snorm T w ψ ^ m := snorm_vcomp_le hT w f ψ
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (M ^ m / (m.factorial : ℝ)) :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, M ^ m / (m.factorial : ℝ)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]

/-- Two times one eighth is one quarter in the extended nonnegative reals. -/
private theorem ennreal_two_mul_eighth_local :
    (2 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 / 4 := by
  have h8 : (1 : ℝ≥0∞) / 8 = ((1 / 8 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0)).symm
  have h4 : (1 : ℝ≥0∞) / 4 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)).symm
  rw [h8, h4, ← ENNReal.coe_two, ← ENNReal.coe_mul]
  congr 1
  norm_num

/- Proof outline. Let `T := degLE Set.univ D`, a lower set of fast indices. For large `‖c‖` the
linear log `ℓ` has `snorm T w ℓ ≤ K` with `K` independent of `c`, and the linear defect `Δ` satisfies
`snorm T w (Δ - 1) ≤ 1/4`. The fiber is `F = E * R` with `E = exp ℓ` and `R` the balanced reciprocal of `Δ`.
The formal reciprocal of `E` is `exp (-ℓ)`, of norm at most `exp K`; the reciprocal of `R` has norm at most `2`
by a Neumann series. The analytic reciprocal of `F` is the unique series `G` with `F * G = 1`, which is
`exp (-ℓ) * R⁻¹`; submultiplicativity then gives the constant `C = 2 exp K`. -/
/-- At a large complex slope the reciprocal of the normalized linear output fiber has a fixed weighted bound on the
fast indices of bounded degree, with no sector condition on the slope (the first factor of the reduced fiber step).
Source: `08-mixed.tex:878–905,1094–1118`. -/
theorem fastFiberOne_inv_snorm_le_of_large_slope (S : MixedSpec) (h : S.damped = true) (w : ℝ≥0)
    (hw : 4 * (w : ℝ) ≤ S.profileRadius) :
    ∃ L C : ℝ, ∀ η : ComplexSpace S.ordinaryDimension,
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      ∀ (c z' : ℂ) (D : ℕ), 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L ≤ ‖c‖ →
        snorm (degLE Set.univ D) w (ser fun κ => mixedCoefficientAnalytic (fun z => z⁻¹)
          (fun κ' => fastFiberOne S κ' (c, z', η)) κ) ≤ ENNReal.ofReal C := by
  let n : ℕ := S.left.count + S.right.count
  let B : ℝ := S.field.bound
  let B₀ : ℝ≥0 := S.field.bound.toNNReal
  let σ₀ : ℝ≥0 := (2 / S.stateRadius).toNNReal
  let P₀ : ℝ≥0 := (2 ^ n : ℝ≥0)
  let r₀ : ℝ≥0 := (S.stateRadius / 8).toNNReal
  let Mderiv₀ : ℝ≥0 := 2 * σ₀ * B₀ * P₀
  let Mrow₀ : ℝ≥0 := 2 * B₀ * P₀ * (σ₀ + 1)
  let gap : ℝ := imbalanceGap (mixedRoomData S)
  let gap₀ : ℝ≥0 := gap.toNNReal
  let K₀ : ℝ≥0 := gap₀⁻¹ * (Mderiv₀ + Mrow₀)
  let K : ℝ := K₀
  let Cseed : ℝ := ∑' m : ℕ, K ^ m / (m.factorial : ℝ)
  let thresholdGraph : ℝ := 64 * S.field.bound * 2 ^ n / S.stateRadius
  let thresholdInput : ℝ :=
    32 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) / S.stateRadius
  let thresholdSmall : ℝ := 16 * S.field.bound * 2 ^ n
  let thresholdEighth : ℝ := 32 * S.field.bound * 2 ^ n
  let L : ℝ := max thresholdGraph (max thresholdInput (max thresholdSmall thresholdEighth))
  let C : ℝ := 2 * Cseed
  have hCseed : 0 ≤ Cseed := tsum_nonneg fun m => by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨L, C, ?_⟩
  intro η hη c z' D hD hLc
  let x : MixedChartParameter S := (c, 0, η)
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let q₀ : ℝ≥0 := (2 * (w : ℝ) / S.profileRadius).toNNReal
  let qE : ℝ≥0∞ := q₀
  let δ : ℝ≥0∞ :=
    ((1 - qE)⁻¹) ^ (S.left.count + S.right.count) - 1
  let κ₀ : ℝ≥0 := (2 / ‖c‖).toNNReal
  let G₀ : ℝ≥0 := κ₀ * 2 * B₀ * P₀
  let p : ℝ≥0∞ := snorm T w (graphSer S x)
  have hLgraph : thresholdGraph ≤ L := by
    dsimp [L]
    exact le_max_left _ _
  have hLinput : thresholdInput ≤ L := by
    dsimp [L]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hLsmall : thresholdSmall ≤ L := by
    dsimp [L]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hLeighth : thresholdEighth ≤ L := by
    dsimp [L]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdGraph : thresholdGraph ≤ ‖c‖ := hLgraph.trans hLc
  have hthresholdInput : thresholdInput ≤ ‖c‖ := hLinput.trans hLc
  have hthresholdSmall : thresholdSmall ≤ ‖c‖ := hLsmall.trans hLc
  have hthresholdEighth : thresholdEighth ≤ ‖c‖ := hLeighth.trans hLc
  have hbigGraph : 64 * S.field.bound * 2 ^ n / S.stateRadius ≤ ‖c‖ := by
    simpa [thresholdGraph] using hthresholdGraph
  have hbigInput : 32 * S.field.bound * 2 ^ n *
      (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖ := by
    simpa [thresholdInput] using hthresholdInput
  have hc : 0 < ‖c‖ := by
    have hnum : 0 < 64 * S.field.bound * 2 ^ n / S.stateRadius := by
      apply div_pos
      · exact mul_pos (mul_pos (by norm_num) S.field.bound_positive)
          (pow_pos (by norm_num) n)
      · exact S.stateRadius_positive
    exact lt_of_lt_of_le hnum hbigGraph
  have hqreal : (q₀ : ℝ) = 2 * (w : ℝ) / S.profileRadius := by
    dsimp [q₀]
    exact Real.coe_toNNReal _
      (div_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg w))
        S.profileRadius_positive.le)
  have hqleR : 2 * (w : ℝ) / S.profileRadius ≤ 1 / 2 := by
    apply (div_le_iff₀ S.profileRadius_positive).2
    nlinarith [hw]
  have hqle : q₀ ≤ (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [hqreal]
    exact hqleR
  have hq1 : q₀ < 1 := lt_of_le_of_lt hqle (by norm_num)
  have hqEle : qE ≤ (1 / 2 : ℝ≥0∞) := by
    change (q₀ : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞)
    simpa using (ENNReal.coe_le_coe.mpr hqle)
  have hqtop : qE < ⊤ := lt_of_le_of_lt hqEle (by norm_num)
  have hδ : δ ≤ (2 ^ n : ℝ≥0∞) := by
    dsimp [δ]
    calc
      _ ≤ ((1 - qE)⁻¹) ^ n := tsub_le_self
      _ ≤ _ := by
        have hden : (1 : ℝ≥0∞) / 2 ≤ 1 - qE := by
          rw [ENNReal.le_sub_iff_add_le_right (ne_of_lt hqtop)
            (hqEle.trans (by norm_num))]
          calc
            (1 : ℝ≥0∞) / 2 + qE ≤ 1 / 2 + 1 / 2 := by gcongr
            _ = 1 := ENNReal.add_halves 1
        have hinv : (1 - qE)⁻¹ ≤ 2 := by
          calc
            _ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr hden
            _ = 2 := by norm_num
        exact pow_le_pow_left' hinv _
  have hP₀cast : (P₀ : ℝ≥0∞) = (2 ^ n : ℝ≥0∞) := by
    simp [P₀, ENNReal.coe_pow]
  have hδP₀ : δ ≤ (P₀ : ℝ≥0∞) := by
    exact hδ.trans (le_of_eq hP₀cast.symm)
  have hstate :
      ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * (r₀ : ℝ≥0∞) ≤ 1 / 4 :=
    (stateWeightEighth_local S).le
  have hfieldDeriv := jnorm_derivative_fieldSer_le S h hη T w q₀ r₀ hqreal hq1 hstate
  have hMderiv :
      jnorm T w r₀ (PowerSeries.derivative (fieldSer S η)) ≤ (Mderiv₀ : ℝ≥0∞) := by
    calc
      _ ≤ 2 * (σ₀ : ℝ≥0∞) * (B₀ : ℝ≥0∞) * δ := hfieldDeriv
      _ ≤ 2 * (σ₀ : ℝ≥0∞) * (B₀ : ℝ≥0∞) * (P₀ : ℝ≥0∞) := by
        exact mul_le_mul_of_nonneg_left hδP₀ (by positivity)
      _ = (Mderiv₀ : ℝ≥0∞) := by simp [Mderiv₀, ENNReal.coe_mul, ENNReal.coe_pow]
  have hinput := inputSer_norm_le_of_large_slope S h hη (w := w) hw hD hbigInput
  have hinputDeriv : jnorm T w r₀
      (PowerSeries.derivative (inputSer S x)) ≤ 1 := by
    exact hinput.1
  have hσreal : (σ₀ : ℝ) = 2 / S.stateRadius := by
    dsimp [σ₀]
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) S.stateRadius_positive.le)
  have hBreal : (B₀ : ℝ) = S.field.bound := by
    dsimp [B₀]
    exact Real.coe_toNNReal _ S.field.bound_positive.le
  have hPreal : (P₀ : ℝ) = 2 ^ n := by simp [P₀]
  have hMrowReal : (Mrow₀ : ℝ) =
      2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) := by
    change (2 : ℝ) * (B₀ : ℝ) * (P₀ : ℝ) * ((σ₀ : ℝ) + 1) = _
    rw [hσreal, hBreal, hPreal]
  have hrowZero : snorm T w (PowerSeries.coeff 0 (inputRhsSer S x)) ≤
      (Mrow₀ : ℝ≥0∞) := by
    calc
      _ ≤ ENNReal.ofReal
          (2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1)) := by
            exact hinput.2.2
      _ = ENNReal.ofReal (Mrow₀ : ℝ) := by rw [hMrowReal]
      _ = (Mrow₀ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
  have hBetaCoeff : ∀ μ ∈ T,
      ‖cf (betaSer S x) μ‖ ≤
        1 * ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
    intro μ hμ
    rw [betaSer, cf_ser]
    by_cases hbal : mixedChartImbalance S μ = 0
    · by_cases hμ0 : μ = 0
      · subst μ
        have hzero : fastInputRhs S x.2.2
            (fun μ m => fastInputCoeff S x.1 x.2.2 μ m) 0 0 = 0 :=
          fastInputRhs_zero_index_large_slope_local S x.2.2
            (fastInputCoeff S x.1 x.2.2) 0
        have hβzero : fastBeta S 0 x = 0 := by simp [fastBeta]
        have hRHSzero : cf (PowerSeries.coeff 0 (inputRhsSer S x)) 0 = 0 := by
          rw [cf_inputRhsSer_large_slope_local]
          rw [hzero]
          simp
        rw [hβzero, hRHSzero]
        norm_num
      · have hβ : fastBeta S μ x =
            -fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0 := by
          simp [fastBeta, hbal, hμ0]
        rw [hβ, cf_inputRhsSer_large_slope_local]
        simp [norm_neg]
    · simp [fastBeta, hbal]
  have hBetaBoundAux : snorm T w (betaSer S x) ≤
      snorm T w (PowerSeries.coeff 0 (inputRhsSer S x)) := by
    simpa using (snorm_le_of_coeff_le (T := T) (w := w)
      (s := betaSer S x) (t := PowerSeries.coeff 0 (inputRhsSer S x)) (K := 1) hBetaCoeff)
  have hBetaBound : snorm T w (betaSer S x) ≤ (Mrow₀ : ℝ≥0∞) :=
    hBetaBoundAux.trans hrowZero
  have hBseries : ser (fastDerivComposition S x) =
      vcomp (PowerSeries.derivative (fieldSer S η)) (graphSer S x) := by
    apply ser_ext
    intro μ
    rw [cf_ser, fastDerivComposition_series S h x hη μ]
  have hgraph := fastGraph_snorm_le_of_large_slope_local S h hη
    (w := w) hw hD hbigGraph
  have hpBound : p ≤ (G₀ : ℝ≥0∞) := by
    simpa [p, G₀, κ₀, B₀, P₀, ENNReal.coe_mul, ENNReal.coe_pow] using hgraph
  have hκreal : (κ₀ : ℝ) = 2 / ‖c‖ := by
    dsimp [κ₀]
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) (norm_nonneg c))
  have hGreal : (G₀ : ℝ) = 4 * S.field.bound * 2 ^ n / ‖c‖ := by
    change (κ₀ : ℝ) * 2 * (B₀ : ℝ) * (P₀ : ℝ) = _
    rw [hκreal, hBreal, hPreal]
    field_simp [ne_of_gt hc]
    ring_nf
  have hlargeMul : 64 * S.field.bound * 2 ^ n ≤ ‖c‖ * S.stateRadius := by
    have h := (div_le_iff₀ S.stateRadius_positive).mp hbigGraph
    exact h
  have hr₀real : (r₀ : ℝ) = S.stateRadius / 8 := by
    dsimp [r₀]
    exact Real.coe_toNNReal _ (div_nonneg S.stateRadius_positive.le (by norm_num))
  have hG₀r : G₀ ≤ r₀ := by
    apply NNReal.coe_le_coe.mp
    rw [hGreal, hr₀real]
    apply (div_le_iff₀ hc).2
    have hBpow : 0 ≤ S.field.bound * 2 ^ n :=
      mul_nonneg (by rw [← hBreal]; exact NNReal.coe_nonneg _)
        (by positivity)
    have hlargeSmall : 32 * S.field.bound * 2 ^ n ≤ ‖c‖ * S.stateRadius := by
      nlinarith [hlargeMul, hBpow]
    have htarget : 4 * S.field.bound * 2 ^ n ≤ S.stateRadius / 8 * ‖c‖ := by
      calc
        _ = (32 * S.field.bound * 2 ^ n) / 8 := by ring_nf
        _ ≤ (‖c‖ * S.stateRadius) / 8 :=
          div_le_div_of_nonneg_right hlargeSmall (by norm_num : (0 : ℝ) ≤ 8)
        _ = S.stateRadius / 8 * ‖c‖ := by ring_nf
    exact htarget
  have hsmallMul : 16 * S.field.bound * 2 ^ n ≤ ‖c‖ := by
    simpa [thresholdSmall] using hthresholdSmall
  have hEighthMul : 32 * S.field.bound * 2 ^ n ≤ ‖c‖ := by
    simpa [thresholdEighth] using hthresholdEighth
  have hG₀quarter : G₀ ≤ (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [hGreal]
    apply (div_le_iff₀ hc).2
    have hBpow : 0 ≤ S.field.bound * 2 ^ n :=
      mul_nonneg (by rw [← hBreal]; exact NNReal.coe_nonneg _)
        (by positivity)
    have htarget : 4 * S.field.bound * 2 ^ n ≤ (1 / 4) * ‖c‖ := by
      calc
        _ = (16 * S.field.bound * 2 ^ n) / 4 := by ring_nf
        _ ≤ ‖c‖ / 4 :=
          div_le_div_of_nonneg_right hsmallMul (by norm_num : (0 : ℝ) ≤ 4)
        _ = (1 / 4) * ‖c‖ := by ring_nf
    exact htarget
  have hG₀eighth : G₀ ≤ (1 / 8 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [hGreal]
    apply (div_le_iff₀ hc).2
    have htarget : 4 * S.field.bound * 2 ^ n ≤ (1 / 8) * ‖c‖ := by
      calc
        _ = (32 * S.field.bound * 2 ^ n) / 8 := by ring_nf
        _ ≤ ‖c‖ / 8 :=
          div_le_div_of_nonneg_right hEighthMul (by norm_num : (0 : ℝ) ≤ 8)
        _ = (1 / 8) * ‖c‖ := by ring_nf
    exact htarget
  have hpR₀ : p ≤ (r₀ : ℝ≥0∞) :=
    hpBound.trans (ENNReal.coe_le_coe.mpr hG₀r)
  have hpQuarter : p ≤ (1 / 4 : ℝ≥0∞) :=
    hpBound.trans (by simpa using (ENNReal.coe_le_coe.mpr hG₀quarter))
  have hpEighth : p ≤ (1 / 8 : ℝ≥0∞) :=
    hpBound.trans (by simpa using (ENNReal.coe_le_coe.mpr hG₀eighth))
  have hT : IsLowerSet T := isLowerSet_degLE
    (by intro μ ν hνμ hμ; trivial) D
  have hgraphField : snorm T w (ser (fastDerivComposition S x)) ≤
      (Mderiv₀ : ℝ≥0∞) := by
    rw [hBseries]
    calc
      _ ≤ jnorm T w r₀ (PowerSeries.derivative (fieldSer S η)) :=
        snorm_vcomp_le_jnorm_local hT w r₀
          (PowerSeries.derivative (fieldSer S η)) (graphSer S x) hpR₀
      _ ≤ (Mderiv₀ : ℝ≥0∞) := hMderiv
  have hgapPos : 0 < gap := imbalanceGap_pos (mixedRoomData S)
  have hgapReal : (gap₀ : ℝ) = gap := Real.coe_toNNReal _ hgapPos.le
  have hgap₀pos : 0 < gap₀ := Real.toNNReal_pos.mpr hgapPos
  have hgap₀ne : gap₀ ≠ 0 := hgap₀pos.ne'
  have hgapInvReal : ((gap₀⁻¹ : ℝ≥0) : ℝ) = gap⁻¹ := by
    rw [NNReal.coe_inv, hgapReal]
  have hgapInvENN : ((gap₀⁻¹ : ℝ≥0) : ℝ≥0∞) = (gap₀ : ℝ≥0∞)⁻¹ :=
    ENNReal.coe_inv hgap₀ne
  have hLcoeff : ∀ μ ∈ T,
      ‖cf (ser (fastLinearLog S x)) μ‖ ≤
        (gap₀⁻¹ : ℝ≥0) * ‖cf (ser (fastDerivComposition S x) - betaSer S x) μ‖ := by
    intro μ hμ
    rw [cf_ser, cf_sub', cf_ser, betaSer, cf_ser]
    by_cases hbal : mixedChartImbalance S μ = 0
    · simp [fastLinearLog, hbal]
      exact mul_nonneg (NNReal.coe_nonneg (gap₀⁻¹)) (norm_nonneg _)
    · have hgap : gap ≤ |(mixedChartImbalance S μ : ℝ)| := imbalanceGap_le S hbal
      have hgapabs : 0 < |(mixedChartImbalance S μ : ℝ)| := lt_of_lt_of_le hgapPos hgap
      have hratio :
          ‖fastDerivComposition S x μ - fastBeta S μ x‖ /
              |(mixedChartImbalance S μ : ℝ)| ≤
            ‖fastDerivComposition S x μ - fastBeta S μ x‖ / gap := by
        apply (div_le_div_iff₀ hgapabs hgapPos).2
        exact mul_le_mul_of_nonneg_left hgap (norm_nonneg _)
      simp only [fastLinearLog, hbal, if_false]
      rw [norm_div, Complex.norm_ratCast]
      calc
        _ ≤ ‖fastDerivComposition S x μ - fastBeta S μ x‖ / gap := hratio
        _ = (gap₀⁻¹ : ℝ) *
            ‖fastDerivComposition S x μ - fastBeta S μ x‖ := by
          calc
            _ = ‖fastDerivComposition S x μ - fastBeta S μ x‖ * gap⁻¹ := by
              rw [div_eq_mul_inv]
            _ = gap⁻¹ * ‖fastDerivComposition S x μ - fastBeta S μ x‖ := by ring
            _ = (gap₀⁻¹ : ℝ) *
                ‖fastDerivComposition S x μ - fastBeta S μ x‖ := by
                  rw [← hgapReal]
  have hLsnormAux : snorm T w (ser (fastLinearLog S x)) ≤
      ((gap₀⁻¹ : ℝ≥0) : ℝ≥0∞) * snorm T w
        (ser (fastDerivComposition S x) - betaSer S x) := by
    simpa [L] using (snorm_le_of_coeff_le (T := T) (w := w)
      (s := ser (fastLinearLog S x))
      (t := ser (fastDerivComposition S x) - betaSer S x)
      (K := gap₀⁻¹) hLcoeff)
  have hLnorm : snorm T w (ser (fastLinearLog S x)) ≤ ENNReal.ofReal K := by
    calc
      _ ≤ ((gap₀⁻¹ : ℝ≥0) : ℝ≥0∞) *
          snorm T w (ser (fastDerivComposition S x) - betaSer S x) := hLsnormAux
      _ ≤ ((gap₀⁻¹ : ℝ≥0) : ℝ≥0∞) *
          (snorm T w (ser (fastDerivComposition S x)) + snorm T w (betaSer S x)) :=
            mul_le_mul_of_nonneg_left (snorm_sub_le T w _ _) (by positivity)
      _ ≤ ((gap₀⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ((Mderiv₀ : ℝ≥0∞) + (Mrow₀ : ℝ≥0∞)) :=
            mul_le_mul_of_nonneg_left (add_le_add hgraphField hBetaBound) (by positivity)
      _ = (K₀ : ℝ≥0∞) := by
            change ((gap₀⁻¹ : ℝ≥0) : ℝ≥0∞) *
              (((Mderiv₀ + Mrow₀ : ℝ≥0) : ℝ≥0∞)) =
                ((gap₀⁻¹ * (Mderiv₀ + Mrow₀) : ℝ≥0) : ℝ≥0∞)
            rw [← ENNReal.coe_mul]
      _ = ENNReal.ofReal K := by
            simp [K, ENNReal.ofReal_coe_nnreal]
  have htail := snorm_summed_log_le_graph_local S h hη hD hbigGraph hbigInput
    w r₀ hpR₀ hinputDeriv
  have hpsiBound : snorm T w
      (vcomp (inputSer S x) (graphSer S x) + ser (fastLinearLog S x)) ≤ p := by
    simpa [T, x, p] using htail
  have hpsiHalf : snorm T w
      (vcomp (inputSer S x) (graphSer S x) + ser (fastLinearLog S x)) ≤ 1 / 2 := by
    calc
      _ ≤ p := hpsiBound
      _ ≤ 1 / 4 := hpQuarter
      _ ≤ 1 / 2 := by norm_num
  have hdefectExp := fastLinearDefect_exp_agree_large_slope_local S h hη hD
    hbigGraph hbigInput
  have hExpCoeff : ∀ j, ‖expCoeff j‖ ≤ 1 := by
    intro j
    rw [expCoeff, norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
      (by positivity)
  let ψ : FastSeries (S.left.count + S.right.count) :=
    vcomp (inputSer S x) (graphSer S x) + ser (fastLinearLog S x)
  let A : FastSeries (S.left.count + S.right.count) := ser (fastLinearDefect S x)
  let V : FastSeries (S.left.count + S.right.count) := scomp expCoeff ψ
  have hExpDev : snorm T w (V - 1) ≤ 2 * snorm T w ψ := by
    have h := snorm_scomp_sub_le_two hT w hExpCoeff hpsiHalf
    simpa [V, expCoeff] using h
  have hDefectAgree : AgreeOn T A V := by
    simpa [A, V, ψ, x] using hdefectExp
  have hDefectDev : snorm T w (A - 1) ≤ 2 * p := by
    have hcongr : snorm T w (A - 1) = snorm T w (V - 1) := by
      apply snorm_congr
      intro μ hμ
      rw [cf_sub', cf_sub']
      exact congrArg (fun z : ℂ => z - cf (1 : FastSeries (S.left.count + S.right.count)) μ)
        (hDefectAgree μ hμ)
    rw [hcongr]
    calc
      _ ≤ 2 * snorm T w ψ := hExpDev
      _ ≤ 2 * p := by gcongr
  have hDefectEighth : snorm T w (A - 1) ≤ 1 / 4 := by
    calc
      _ ≤ 2 * p := hDefectDev
      _ ≤ 2 * (1 / 8 : ℝ≥0∞) := by gcongr
      _ = 1 / 4 := ennreal_two_mul_eighth_local
  have hInvDev := snorm_analytic_inv_sub_le hT w (fastLinearDefect_zero S x)
    (hDefectEighth.trans (by norm_num))
  have hBalancedDev := snorm_balancedReciprocal_sub_le_local S x T w
  have hRhalf : snorm T w (ser (fastBalancedReciprocal S x) - 1) ≤ 1 / 2 := by
    calc
      _ ≤ snorm T w
          (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastLinearDefect S x)) - 1) :=
            hBalancedDev
      _ ≤ 2 * snorm T w (A - 1) := by simpa [A] using hInvDev
      _ ≤ 2 * (1 / 4 : ℝ≥0∞) := by gcongr
      _ = 1 / 2 := ennreal_two_mul_quarter_local
  have hR0 : fastBalancedReciprocal S x 0 = 1 := by
    simp only [fastBalancedReciprocal, mixedChartImbalance_zero, if_true]
    rw [mixedCoefficientAnalytic_zero_fiberOneInv, fastLinearDefect_zero]
    norm_num
  have hRinvBound : snorm T w
      (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x))) ≤ 2 := by
    have h1 := snorm_analytic_inv_sub_le hT w hR0 hRhalf
    calc
      _ ≤ 1 + snorm T w
          (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x)) - 1) :=
            snorm_le_one_add T w _
      _ ≤ 1 + 2 * snorm T w (ser (fastBalancedReciprocal S x) - 1) := by gcongr
      _ ≤ 1 + 2 * (1 / 2 : ℝ≥0∞) := by gcongr
      _ = 2 := by rw [ennreal_two_mul_half_local, one_add_one_eq_two]
  have hEG := fastLinearSeed_mul_neg_scomp_local S x
  have hRI := ser_mul_mixedInv_local (fastBalancedReciprocal S x) (by rw [hR0]; norm_num)
  have hFI := ser_mul_mixedInv_local (fun κ => fastFiberOne S κ x)
    (by
      show fastFiberOne S 0 x ≠ 0
      rw [fastFiberOne_zero]
      norm_num)
  have hF := fastFiberOne_ser S x
  have hcneg : ∀ m : ℕ, ‖(-1 : ℂ) ^ m / (m.factorial : ℂ)‖ ≤ 1 / (m.factorial : ℝ) := by
    intro m
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have hKnonneg : (0 : ℝ) ≤ K := NNReal.coe_nonneg _
  have hGbound := snorm_scomp_factorial_le_local hT w (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ))
    hcneg hKnonneg hLnorm
  have hFG : ser (fun κ => fastFiberOne S κ x) *
      (scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
        ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x))) = 1 := by
    rw [hF]
    calc
      ser (fastLinearSeed S x) * ser (fastBalancedReciprocal S x) *
          (scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
            ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x)))
          = (ser (fastLinearSeed S x) *
              scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x))) *
            (ser (fastBalancedReciprocal S x) *
              ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x))) := by
            ring
      _ = 1 := by rw [hEG, hRI, one_mul]
  have hIF : ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fun κ => fastFiberOne S κ x)) =
      scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
        ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x)) := by
    calc
      ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fun κ => fastFiberOne S κ x))
          = ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fun κ => fastFiberOne S κ x)) * 1 :=
            (mul_one _).symm
      _ = ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fun κ => fastFiberOne S κ x)) *
            (ser (fun κ => fastFiberOne S κ x) *
              (scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
                ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x)))) := by
            rw [hFG]
      _ = (ser (fun κ => fastFiberOne S κ x) *
            ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fun κ => fastFiberOne S κ x))) *
            (scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
              ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x))) := by
            ring
      _ = scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
            ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x)) := by
            rw [hFI, one_mul]
  have hgoal : snorm T w (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
      (fun κ => fastFiberOne S κ x))) ≤ ENNReal.ofReal C := by
    rw [hIF]
    calc
      snorm T w (scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ)) (ser (fastLinearLog S x)) *
          ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fastBalancedReciprocal S x)))
          ≤ snorm T w (scomp (fun j => (-1 : ℂ) ^ j / (j.factorial : ℂ))
              (ser (fastLinearLog S x))) *
            snorm T w (ser (mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
              (fastBalancedReciprocal S x))) :=
          snorm_mul_le hT w _ _
      _ ≤ ENNReal.ofReal Cseed * 2 :=
          mul_le_mul hGbound hRinvBound (by positivity) (by positivity)
      _ = ENNReal.ofReal C := by
        dsimp [C]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hCseed]
        congr 1
        ring
  exact hgoal

end Hilbert16.MixedLayers
