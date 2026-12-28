import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastGraphBound
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastInputFix
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
import Hilbert16.MixedLayers.Pending.ImbalanceGap
import Hilbert16.MixedLayers.Pending.JnormAdd
import Hilbert16.MixedLayers.Pending.JnormDegLE
import Hilbert16.MixedLayers.Pending.JnormFieldDeriv
import Hilbert16.MixedLayers.Pending.JnormFieldRow
import Hilbert16.MixedLayers.Pending.JnormMul
import Hilbert16.MixedLayers.Pending.JnormMulStrict
import Hilbert16.MixedLayers.Pending.JointProductSeries
import Hilbert16.MixedLayers.Pending.ProductCongrStrict
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

private theorem left_intercept_norm_le_imbalanceSize (S : MixedSpec)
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

private theorem right_intercept_norm_le_imbalanceSize (S : MixedSpec)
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

private theorem mixedLeftCost_norm_le_degree (S : MixedSpec) (μ : MixedFastIndex S) :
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
          exact mul_le_mul_of_nonneg_right (left_intercept_norm_le_imbalanceSize S j)
            (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem mixedRightCost_norm_le_degree (S : MixedSpec) (μ : MixedFastIndex S) :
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
          exact mul_le_mul_of_nonneg_right (right_intercept_norm_le_imbalanceSize S j)
            (Nat.cast_nonneg _)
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
          exact add_le_add (mixedRightCost_norm_le_degree S μ)
            (mixedLeftCost_norm_le_degree S μ)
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

private theorem input_divisor_large_slope (S : MixedSpec) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    {μ : MixedFastIndex S} (hμ : additiveFastDegree μ ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ‖c‖ / 2 ≤
      ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * c‖ := by
  have hΛ : 0 ≤ (fastImbalanceSize S : ℝ) := NNReal.coe_nonneg _
  have hdeg : (additiveFastDegree μ : ℝ) ≤ D := by exact_mod_cast hμ
  have himb : ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      (fastImbalanceSize S : ℝ) * D := by
    calc
      _ = ‖imbW S μ‖ := by simp [imbW]
      _ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) :=
        norm_imbW_le_degree_local S μ
      _ ≤ (fastImbalanceSize S : ℝ) * D := mul_le_mul_of_nonneg_left hdeg hΛ
  have hsmall : (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ / 2 := by linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htri : (m : ℝ) * ‖c‖ - ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * c‖ := by
    calc
      _ = ‖(m : ℂ) * c‖ - ‖(mixedChartImbalance S μ : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖(m : ℂ) * c - (mixedChartImbalance S μ : ℂ)‖ := norm_sub_norm_le _ _
      _ = _ := by rw [norm_sub_rev]
  nlinarith [norm_nonneg c]

private theorem fastInputRhs_zero_index_large_slope (S : MixedSpec)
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

private theorem fastInputCoeff_equation_large_slope (S : MixedSpec) {c : ℂ}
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
      fastInputRhs_zero_index_large_slope S η _ m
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
        input_divisor_large_slope S hD hμ hmpos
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

private theorem cf_inputRhsSer_large_slope (S : MixedSpec)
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

/-- At large slope the coefficients of the input series solve the homological equation: `(imbalance - m c)` times
the degree-`m` coefficient of the input is the detuning `β` at `m = 0`, minus the degree-`m` coefficient of the
right-hand side. -/
theorem fastInput_coeff_eq_large_slope (S : MixedSpec) {c : ℂ}
    (hc : 0 < ‖c‖) {η : ComplexSpace S.ordinaryDimension} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖) {μ : MixedFastIndex S}
    (hμ : additiveFastDegree μ ≤ D) (m : ℕ) :
    ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) *
        cf (PowerSeries.coeff m (inputSer S (c, 0, η))) μ =
      (if m = 0 then fastBeta S μ (c, 0, η) else 0) -
        cf (PowerSeries.coeff m (inputRhsSer S (c, 0, η))) μ := by
  rw [cf_inputSer, cf_inputRhsSer_large_slope]
  simpa [sub_neg_eq_add] using
    (fastInputCoeff_equation_large_slope S hc hD hμ m)

private theorem fastInput_deriv_coeff_le_large_slope (S : MixedSpec) {c : ℂ}
    (hc : 0 < ‖c‖) {η : ComplexSpace S.ordinaryDimension} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖) {μ : MixedFastIndex S}
    (hμ : additiveFastDegree μ ≤ D) (m : ℕ) :
    ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S (c, 0, η)))) μ‖ ≤
      2 / ‖c‖ * ‖cf (PowerSeries.coeff (m + 1) (inputRhsSer S (c, 0, η))) μ‖ := by
  have heq := fastInput_coeff_eq_large_slope S hc hD (η := η) hμ (m + 1)
  rw [if_neg (Nat.succ_ne_zero m), zero_sub] at heq
  rw [cf_inputSer] at heq
  have hdiv := input_divisor_large_slope S hD hμ (m := m + 1) (by omega)
  have hnorm :
      ‖(mixedChartImbalance S μ : ℂ) - ((m + 1 : ℕ) : ℂ) * c‖ *
        ‖fastInputCoeff S c η μ (m + 1)‖ =
          ‖cf (PowerSeries.coeff (m + 1) (inputRhsSer S (c, 0, η))) μ‖ := by
    rw [← norm_mul, heq, norm_neg]
  rw [cf_derivative_inputSer, norm_mul]
  have hm1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    push_cast
    ring
  rw [hm1, div_mul_eq_mul_div, le_div_iff₀ hc]
  push_cast at hdiv hnorm
  have hH := norm_nonneg (fastInputCoeff S c η μ (m + 1))
  nlinarith [mul_le_mul_of_nonneg_right hdiv hH]

private theorem inputSer_norm_le_of_large_slope (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ℝ≥0} (hw : 4 * (w : ℝ) ≤ S.profileRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
      S.stateRadius ≤ ‖c‖) :
    jnorm (degLE Set.univ D) w (S.stateRadius / 8).toNNReal
        (PowerSeries.derivative (inputSer S (c, 0, η))) ≤ 1 ∧
      snorm (degLE Set.univ D) w (PowerSeries.coeff 0 (inputSer S (c, 0, η))) ≤
        ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ *
          (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1))) ∧
      snorm (degLE Set.univ D) w (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) ≤
        ENNReal.ofReal
          (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1)) := by
  let n : ℕ := S.left.count + S.right.count
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let x : MixedChartParameter S := (c, 0, η)
  let q : ℝ≥0 := (2 * (w : ℝ) / S.profileRadius).toNNReal
  let qE : ℝ≥0∞ := q
  let B₀ : ℝ≥0 := S.field.bound.toNNReal
  let B : ℝ≥0∞ := B₀
  let σ₀ : ℝ≥0 := (2 / S.stateRadius).toNNReal
  let σ : ℝ≥0∞ := σ₀
  let r₀ : ℝ≥0 := (S.stateRadius / 8).toNNReal
  let κ₀ : ℝ≥0 := (2 / ‖c‖).toNNReal
  let δ : ℝ≥0∞ := ((1 - qE)⁻¹) ^ n - 1
  let C : ℝ := 2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1)
  have hqreal : (q : ℝ) = 2 * (w : ℝ) / S.profileRadius := by
    dsimp [q]
    exact Real.coe_toNNReal _
      (div_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg w)) S.profileRadius_positive.le)
  have hqleR : 2 * (w : ℝ) / S.profileRadius ≤ 1 / 2 := by
    apply (div_le_iff₀ S.profileRadius_positive).2
    nlinarith [hw]
  have hqle : q ≤ (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [hqreal]
    exact hqleR
  have hq1 : q < 1 := lt_of_le_of_lt hqle (by norm_num)
  have hqEle : qE ≤ (1 / 2 : ℝ≥0∞) := by
    change (q : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞)
    simpa using (ENNReal.coe_le_coe.mpr hqle)
  have hqElt : qE < 1 := lt_of_le_of_lt hqEle (by norm_num)
  have hqtop : qE < ⊤ := lt_of_le_of_lt hqEle (by norm_num)
  have hden : (1 : ℝ≥0∞) / 2 ≤ 1 - qE := by
    rw [ENNReal.le_sub_iff_add_le_right
      (ne_of_lt hqtop) (hqEle.trans (by norm_num))]
    calc
      (1 : ℝ≥0∞) / 2 + qE ≤ 1 / 2 + 1 / 2 := by gcongr
      _ = 1 := ENNReal.add_halves 1
  have hinv : (1 - qE)⁻¹ ≤ 2 := by
    calc
      _ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := by gcongr
      _ = 2 := by norm_num
  have hδ : δ ≤ (2 ^ n : ℝ≥0∞) := by
    dsimp [δ]
    calc
      _ ≤ ((1 - qE)⁻¹) ^ n := tsub_le_self
      _ ≤ _ := pow_le_pow_left' hinv n
  have hradtermPos : 0 < 2 / S.stateRadius + 1 := by
    have hradiusTerm : 0 < 2 / S.stateRadius := div_pos (by norm_num) S.stateRadius_positive
    linarith
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos (by norm_num) S.field.bound_positive)
      (pow_pos (by norm_num) n)) hradtermPos
  have hCnonneg : 0 ≤ C := hCpos.le
  have hbigpos : 0 <
      32 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) / S.stateRadius := by
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by norm_num) S.field.bound_positive)
        (pow_pos (by norm_num) n)) hradtermPos
    · exact S.stateRadius_positive
  have hc : 0 < ‖c‖ := lt_of_lt_of_le hbigpos hbig
  have hBreal : (B₀ : ℝ) = S.field.bound := by
    dsimp [B₀]
    exact Real.coe_toNNReal _ S.field.bound_positive.le
  have hσreal : (σ₀ : ℝ) = 2 / S.stateRadius := by
    dsimp [σ₀]
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) S.stateRadius_positive.le)
  have hrreal : (r₀ : ℝ) = S.stateRadius / 8 := by
    dsimp [r₀]
    exact Real.coe_toNNReal (S.stateRadius / 8)
      (div_nonneg S.stateRadius_positive.le (by norm_num))
  have hκreal : (κ₀ : ℝ) = 2 / ‖c‖ := by
    dsimp [κ₀]
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) (norm_nonneg c))
  have hσrNN : σ₀ * r₀ = (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, hσreal, hrreal]
    field_simp [ne_of_gt S.stateRadius_positive]
    norm_num
  have hσr : σ * (r₀ : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
    change (σ₀ : ℝ≥0∞) * (r₀ : ℝ≥0∞) = _
    rw [← ENNReal.coe_mul, hσrNN]
    norm_num
  have hr : σ * (r₀ : ℝ≥0∞) ≤ 1 / 4 := hσr.le
  have hr2 : σ * (r₀ : ℝ≥0∞) ≤ 1 / 2 := by rw [hσr]; norm_num
  have hrpos : 0 < r₀ := by
    change 0 < (S.stateRadius / 8).toNNReal
    exact Real.toNNReal_pos.mpr (div_pos S.stateRadius_positive (by norm_num))
  have hr0 : r₀ ≠ 0 := hrpos.ne'
  have hbigmul :
      32 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) ≤ ‖c‖ * S.stateRadius := by
    have h := (div_le_iff₀ S.stateRadius_positive).mp hbig
    nlinarith [h]
  have hbudgetR :
      (2 / ‖c‖) * 2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) ≤
        S.stateRadius / 8 := by
    have hnum : 4 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) ≤
        ‖c‖ * (S.stateRadius / 8) := by nlinarith [hbigmul]
    calc
      (2 / ‖c‖) * 2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) =
          (4 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1)) / ‖c‖ := by
            field_simp [hc.ne']
            ring
      _ ≤ S.stateRadius / 8 := by
        apply (div_le_iff₀ hc).2
        nlinarith [hnum]
  have hbudgetNN : κ₀ * 2 * B₀ * (2 ^ n : ℝ≥0) * (σ₀ + 1) ≤ r₀ := by
    apply NNReal.coe_le_coe.mp
    change (κ₀ : ℝ) * 2 * (B₀ : ℝ) * ((2 : ℝ≥0) ^ n : ℝ) *
        ((σ₀ + 1 : ℝ≥0) : ℝ) ≤ (r₀ : ℝ)
    rw [NNReal.coe_add, NNReal.coe_one]
    rw [hκreal, hBreal, hσreal, hrreal]
    norm_cast
    exact_mod_cast hbudgetR
  have hbudgetE :
      (κ₀ : ℝ≥0∞) * 2 * B * (2 ^ n : ℝ≥0∞) * (σ + 1) ≤ (r₀ : ℝ≥0∞) := by
    have hcast :
        ((κ₀ * 2 * B₀ * (2 ^ n : ℝ≥0) * (σ₀ + 1) : ℝ≥0) : ℝ≥0∞) ≤ r₀ := by
      exact_mod_cast hbudgetNN
    simpa [B, σ] using hcast
  have hcontract :
      (κ₀ : ℝ≥0∞) * (2 * B * δ * (σ + 1)) ≤ (r₀ : ℝ≥0∞) := by
    calc
      _ = (κ₀ : ℝ≥0∞) * 2 * B * δ * (σ + 1) := by ring
      _ ≤ (κ₀ : ℝ≥0∞) * 2 * B * (2 ^ n : ℝ≥0∞) * (σ + 1) := by
        gcongr
      _ ≤ _ := hbudgetE
  have hCnn : C.toNNReal = 2 * B₀ * (2 ^ n : ℝ≥0) * (σ₀ + 1) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ hCnonneg, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, hBreal, hσreal]
    dsimp [C]
  have hEtarget : 2 * B * δ * (σ + 1) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ 2 * B * (2 ^ n : ℝ≥0∞) * (σ + 1) := by gcongr
      _ = ((2 * B₀ * (2 ^ n : ℝ≥0) * (σ₀ + 1) : ℝ≥0) : ℝ≥0∞) := by
        simp [B, σ]
      _ = ENNReal.ofReal C := by
        rw [← hCnn]
        rfl
  have hT : IsLowerSet T := isLowerSet_degLE (by intro μ ν hνμ hμ; trivial) D
  let H : StateSeries (S.left.count + S.right.count) :=
    PowerSeries.derivative (inputSer S x)
  have hrow : ∀ (U : Set (MixedFastIndex S)), U ⊆ T → ∀ m,
      snorm U w (PowerSeries.coeff m H) ≤
        (κ₀ : ℝ≥0∞) * snorm U w (PowerSeries.coeff (m + 1) (inputRhsSer S x)) := by
    intro U hU m
    apply snorm_le_of_coeff_le
    intro μ hμ
    have hcoef := fastInput_deriv_coeff_le_large_slope S hc hD (η := η)
      (hU hμ).2 m
    rw [hκreal]
    exact hcoef
  have hmain : jnorm T w r₀ H ≤ 1 := by
    apply jnorm_le_of_degLE
    intro d
    induction d with
    | zero =>
        have h0 : ∀ m, snorm (degLE T 0) w (PowerSeries.coeff m H) = 0 := by
          intro m
          have hle := snorm_le_of_coeff_le (T := degLE T 0) (w := w)
            (s := PowerSeries.coeff m H) (t := PowerSeries.coeff m H) (K := 0) (by
              intro μ hμ
              have hμ0 : μ = 0 := by
                funext i
                have hsum : additiveFastDegree μ = 0 := Nat.le_zero.mp hμ.2
                exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
              rw [hμ0, cf_derivative_inputSer, fastInputCoeff_zero]
              simp)
          simpa using hle
        simp [jnorm, h0]
    | succ d ih =>
        let U : Set (MixedFastIndex S) := degLE T (d + 1)
        have hU : U ⊆ T := fun μ hμ => hμ.1
        have hshift := jnorm_shift_le U w r₀ (f := H) (g := inputRhsSer S x)
          (hrow U hU)
        have hX : jnorm U w r₀ (inputRhsSer S x) ≤ 2 * B * δ * (σ + 1) := by
          calc
            _ ≤ jnorm U w r₀ (PowerSeries.derivative (fieldSer S η)) +
                jnorm U w r₀ (fieldSer S η * H) := jnorm_add_le _ _ _ _ _
            _ ≤ 2 * σ * B * δ +
                jnorm U w r₀ (fieldSer S η) * jnorm (degLE T d) w r₀ H := by
                  exact add_le_add
                    (jnorm_derivative_fieldSer_le S h hη U w q r₀ hqreal hq1 hr)
                    (jnorm_mul_le_strict hT w r₀ (coeff_zero_fieldSer S η) H d)
            _ ≤ 2 * σ * B * δ + (2 * B * δ) * 1 := by
                  gcongr
                  · exact jnorm_fieldSer_le S h hη U w q r₀ hqreal hq1 hr2
            _ = 2 * B * δ * (σ + 1) := by ring
        have hfin : jnorm U w r₀ H * (r₀ : ℝ≥0∞) ≤
            (1 : ℝ≥0∞) * (r₀ : ℝ≥0∞) := by
          calc
            _ ≤ (κ₀ : ℝ≥0∞) * jnorm U w r₀ (inputRhsSer S x) := hshift
            _ ≤ (κ₀ : ℝ≥0∞) * (2 * B * δ * (σ + 1)) := by gcongr
            _ ≤ (r₀ : ℝ≥0∞) := hcontract
            _ = (1 : ℝ≥0∞) * (r₀ : ℝ≥0∞) := by simp
        exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hr0) ENNReal.coe_ne_top).mp hfin
  have hRhs : jnorm T w r₀ (inputRhsSer S x) ≤ 2 * B * δ * (σ + 1) := by
    calc
      _ ≤ jnorm T w r₀ (PowerSeries.derivative (fieldSer S η)) +
          jnorm T w r₀ (fieldSer S η * H) := jnorm_add_le _ _ _ _ _
      _ ≤ 2 * σ * B * δ + jnorm T w r₀ (fieldSer S η) * jnorm T w r₀ H := by
        exact add_le_add
          (jnorm_derivative_fieldSer_le S h hη T w q r₀ hqreal hq1 hr)
          (jnorm_mul_le hT w r₀ (fieldSer S η) H)
      _ ≤ 2 * σ * B * δ + (2 * B * δ) * 1 := by
        gcongr
        · exact jnorm_fieldSer_le S h hη T w q r₀ hqreal hq1 hr2
      _ = 2 * B * δ * (σ + 1) := by ring
  have hconstcoeff : ∀ μ ∈ T,
      ‖cf (PowerSeries.coeff 0 (inputSer S x)) μ‖ ≤
        ((imbalanceGap (mixedRoomData S))⁻¹).toNNReal *
          ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
    intro μ hμ
    by_cases hbal : mixedChartImbalance S μ = 0
    · have hcoeff : cf (PowerSeries.coeff 0 (inputSer S x)) μ = 0 := by
        rw [cf_inputSer]
        by_cases hμ0 : μ = 0
        · subst μ
          exact fastInputCoeff_zero c η 0
        · exact fastInputCoeff_balanced_zero c η hbal
      rw [hcoeff, norm_zero]
      positivity
    · have heq := fastInput_coeff_eq_large_slope S hc hD (η := η) hμ.2 0
      have heq' :
          (mixedChartImbalance S μ : ℂ) * cf (PowerSeries.coeff 0 (inputSer S x)) μ =
            -cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ := by
        simpa [x, fastBeta, hbal] using heq
      have hnorm : |(mixedChartImbalance S μ : ℝ)| *
          ‖cf (PowerSeries.coeff 0 (inputSer S x)) μ‖ =
            ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
        rw [← Complex.norm_ratCast, ← norm_mul, heq', norm_neg]
      have hγ := imbalanceGap_pos (mixedRoomData S)
      have hgap := imbalanceGap_le S hbal
      have hratio :
          1 ≤ (imbalanceGap (mixedRoomData S))⁻¹ *
            |(mixedChartImbalance S μ : ℝ)| := by
        rw [inv_mul_eq_div, le_div_iff₀ hγ, one_mul]
        exact hgap
      calc
        ‖cf (PowerSeries.coeff 0 (inputSer S x)) μ‖ =
            1 * ‖cf (PowerSeries.coeff 0 (inputSer S x)) μ‖ := by ring
        _ ≤ ((imbalanceGap (mixedRoomData S))⁻¹ *
              |(mixedChartImbalance S μ : ℝ)|) *
                ‖cf (PowerSeries.coeff 0 (inputSer S x)) μ‖ :=
          mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
        _ = (imbalanceGap (mixedRoomData S))⁻¹ *
              ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
          calc
            _ = (imbalanceGap (mixedRoomData S))⁻¹ *
                (|(mixedChartImbalance S μ : ℝ)| *
                  ‖cf (PowerSeries.coeff 0 (inputSer S x)) μ‖) := by ring
            _ = _ := by rw [hnorm]
        _ = ((imbalanceGap (mixedRoomData S))⁻¹).toNNReal *
              ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
          exact congrArg (fun a : ℝ => a *
            ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖)
            (Real.coe_toNNReal _ (inv_nonneg.mpr hγ.le)).symm
  have hgappos := imbalanceGap_pos (mixedRoomData S)
  have hconst := snorm_le_of_coeff_le (T := T) (w := w)
    (s := PowerSeries.coeff 0 (inputSer S x))
    (t := PowerSeries.coeff 0 (inputRhsSer S x))
    (K := ((imbalanceGap (mixedRoomData S))⁻¹).toNNReal) (by
      intro μ hμ
      exact hconstcoeff μ hμ)
  refine ⟨?_, ?_, ?_⟩
  · simpa [T, r₀, H, x] using hmain
  · calc
      _ ≤ (((imbalanceGap (mixedRoomData S))⁻¹).toNNReal : ℝ≥0∞) *
          snorm T w (PowerSeries.coeff 0 (inputRhsSer S x)) := hconst
      _ ≤ (((imbalanceGap (mixedRoomData S))⁻¹).toNNReal : ℝ≥0∞) *
          jnorm T w r₀ (inputRhsSer S x) := by
            gcongr
            simpa using snorm_coeff_le_jnorm T w r₀ (inputRhsSer S x) 0
      _ ≤ (((imbalanceGap (mixedRoomData S))⁻¹).toNNReal : ℝ≥0∞) *
          (2 * B * δ * (σ + 1)) := by gcongr
      _ ≤ ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ * C) := by
        have hGcast :
            (((imbalanceGap (mixedRoomData S))⁻¹).toNNReal : ℝ≥0∞) =
              ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹) := rfl
        rw [hGcast]
        calc
          _ ≤ ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹) * ENNReal.ofReal C := by
            gcongr
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
  · calc
      _ ≤ jnorm T w r₀ (inputRhsSer S x) := by
        simpa using snorm_coeff_le_jnorm T w r₀ (inputRhsSer S x) 0
      _ ≤ 2 * B * δ * (σ + 1) := hRhs
      _ ≤ ENNReal.ofReal C := hEtarget


private theorem ennreal_weighted_coeff_le_real {a : ℂ} {w : ℝ≥0} {k : ℕ} {C : ℝ}
    (hC : 0 ≤ C)
    (hle : (‖a‖₊ : ℝ≥0∞) * (w : ℝ≥0∞) ^ k ≤ ENNReal.ofReal C) :
    ‖a‖ * (w : ℝ) ^ k ≤ C := by
  let C₀ : ℝ≥0 := C.toNNReal
  have hC₀ : (C₀ : ℝ) = C := Real.coe_toNNReal _ hC
  have htop : ENNReal.ofReal C = (C₀ : ℝ≥0∞) := by
    rw [← hC₀, ENNReal.ofReal_coe_nnreal]
  rw [htop] at hle
  have hnn : ‖a‖₊ * w ^ k ≤ C₀ := by exact_mod_cast hle
  have hreal : (‖a‖₊ : ℝ) * (w : ℝ) ^ k ≤ (C₀ : ℝ) := by exact_mod_cast hnn
  simpa [coe_nnnorm, hC₀] using hreal

/-- At a large complex slope the balanced detuning coefficients of bounded fast degree have a fixed
weighted bound, with no sector condition on the slope. Source: `08-mixed.tex:836–877,1094–1103`. -/
theorem fastBeta_norm_le_of_large_slope (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : 4 * w ≤ S.profileRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
      S.stateRadius ≤ ‖c‖)
    (μ : MixedFastIndex S) (hμ : additiveFastDegree μ ≤ D) :
    ‖fastBeta S μ (c, 0, η)‖ * w ^ additiveFastDegree μ ≤
      2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) := by
  let w₀ : ℝ≥0 := w.toNNReal
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let C : ℝ := 2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
    (2 / S.stateRadius + 1)
  have hw₀ : (w₀ : ℝ) = w := Real.coe_toNNReal _ hw0
  have hw₀bound : 4 * (w₀ : ℝ) ≤ S.profileRadius := by rw [hw₀]; exact hw
  have hradterm : 0 < 2 / S.stateRadius + 1 := by
    have hr : 0 < 2 / S.stateRadius := div_pos (by norm_num) S.stateRadius_positive
    linarith
  have hpow : 0 < (2 : ℝ) ^ (S.left.count + S.right.count) :=
    pow_pos (by norm_num) _
  have hlarge : 0 < 32 * S.field.bound *
      2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) / S.stateRadius := by
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by norm_num) S.field.bound_positive) hpow) hradterm
    · exact S.stateRadius_positive
  have hc : 0 < ‖c‖ := lt_of_lt_of_le hlarge hbig
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos (by norm_num) S.field.bound_positive) hpow) hradterm
  have hC : 0 ≤ C := hCpos.le
  have hinput := inputSer_norm_le_of_large_slope S h hη hw₀bound hD hbig
  have hμT : μ ∈ T := ⟨Set.mem_univ μ, hμ⟩
  have hcoeff := coeff_le_snorm T w₀ (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) hμT
  have hcoeffBound :
      (‖cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ‖₊ : ℝ≥0∞) *
        (w₀ : ℝ≥0∞) ^ additiveFastDegree μ ≤ ENNReal.ofReal C := by
    exact hcoeff.trans (by simpa [T, C] using hinput.2.2)
  have hcoeffReal := ennreal_weighted_coeff_le_real hC hcoeffBound
  have hβ : ‖fastBeta S μ (c, 0, η)‖ ≤
      ‖cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ‖ := by
    by_cases hbal : μ ≠ 0 ∧ mixedChartImbalance S μ = 0
    · have hbalC : (mixedChartImbalance S μ : ℂ) = 0 := by exact_mod_cast hbal.2
      have heq := fastInput_coeff_eq_large_slope S hc hD (η := η) hμ 0
      have heq' : (0 : ℂ) =
          fastBeta S μ (c, 0, η) - cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ := by
        simpa [hbalC] using heq
      have hβeq : fastBeta S μ (c, 0, η) =
          cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ := by
        exact sub_eq_zero.mp heq'.symm
      rw [hβeq]
    · simp [fastBeta, hbal]
  calc
    ‖fastBeta S μ (c, 0, η)‖ * w ^ additiveFastDegree μ =
        ‖fastBeta S μ (c, 0, η)‖ * (w₀ : ℝ) ^ additiveFastDegree μ := by rw [hw₀]
    _ ≤ ‖cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ‖ *
        (w₀ : ℝ) ^ additiveFastDegree μ :=
      mul_le_mul_of_nonneg_right hβ (pow_nonneg (NNReal.coe_nonneg w₀) _)
    _ ≤ C := hcoeffReal
    _ = 2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
        (2 / S.stateRadius + 1) := rfl

end Hilbert16.MixedLayers
