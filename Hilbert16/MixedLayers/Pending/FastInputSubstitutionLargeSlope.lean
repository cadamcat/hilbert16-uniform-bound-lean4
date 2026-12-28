import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastBetaLargeSlope
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.FastInputLargeSlope
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.JointProductSeries
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormOne
import Hilbert16.MixedLayers.Pending.SnormPow
set_option maxHeartbeats 1200000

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

private theorem snorm_vcomp_le_local {n : ℕ} {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    (f : StateSeries n) (φ : FastSeries n) :
    snorm T w (vcomp f φ) ≤ ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * snorm T w φ ^ m := by
  let term : ℕ → (Fin n →₀ ℕ) → ℝ≥0∞ := fun m d =>
    {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
      (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
        expWeight w d) d
  have hcoeff (d : Fin n →₀ ℕ) :
      (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) ≤
        ∑' m : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) := by
    change (‖(vcomp f φ) d‖₊ : ℝ≥0∞) ≤ _
    simp only [vcomp]
    calc
      (‖∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) ≤
          ∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
            (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) := by
              exact_mod_cast (nnnorm_sum_le _ _)
      _ ≤ ∑' m : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) :=
        ENNReal.sum_le_tsum _
  have hterm (d : Fin n →₀ ℕ) :
      {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d) d ≤
        ∑' m : ℕ, term m d := by
    by_cases hd : ⇑d ∈ T
    · have hd' : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
      simp only [Set.indicator_of_mem hd', term]
      calc
        (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d ≤
            (∑' m : ℕ,
              (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞)) *
                expWeight w d := by
                  exact mul_le_mul_left (hcoeff d) _
        _ = ∑' m : ℕ,
              (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
                expWeight w d := by
                  rw [ENNReal.tsum_mul_right]
    · simp [term, hd]
  calc
    snorm T w (vcomp f φ) ≤ ∑' d : Fin n →₀ ℕ, ∑' m : ℕ, term m d := by
      unfold snorm
      exact ENNReal.tsum_le_tsum hterm
    _ = ∑' m : ℕ, ∑' d : Fin n →₀ ℕ, term m d := ENNReal.tsum_comm
    _ = ∑' m : ℕ, snorm T w (PowerSeries.coeff m f * φ ^ m) := by
      simp [snorm, term]
    _ ≤ ∑' m : ℕ,
          snorm T w (PowerSeries.coeff m f) * snorm T w (φ ^ m) :=
      ENNReal.tsum_le_tsum fun m => snorm_mul_le hT w _ _
    _ ≤ ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * snorm T w φ ^ m :=
      ENNReal.tsum_le_tsum fun m =>
        mul_le_mul_right (snorm_pow_le hT w φ m) _

private theorem snorm_C_mul_local {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0) (a : ℂ)
    (s : FastSeries n) :
    snorm T w (MvPowerSeries.C a * s) = ‖a‖₊ * snorm T w s := by
  unfold snorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  by_cases hd : (⇑d : Fin n → ℕ) ∈ T
  · have hd' : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
    rw [Set.indicator_of_mem hd', Set.indicator_of_mem hd', MvPowerSeries.coeff_C_mul]
    have hnn : (‖a * MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) =
        (‖a‖₊ : ℝ≥0∞) * (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) := by
      rw [nnnorm_mul]
      push_cast
      rfl
    rw [hnn]
    ring
  · have hd' : d ∉ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
    rw [Set.indicator_of_notMem hd', Set.indicator_of_notMem hd', mul_zero]

private theorem ser_mixedCoefficientAnalytic_local {n : ℕ} (f : ℂ → ℂ)
    (a : (Fin n → ℕ) → ℂ) :
    ser (mixedCoefficientAnalytic f a) =
      scomp (fun j => iteratedDeriv j f (a 0) / (j.factorial : ℂ))
        (ser a - MvPowerSeries.C (a 0)) := by
  apply ser_ext
  intro μ
  simpa [cf_ser] using mixedCoefficientAnalytic_eq_cf f a μ

private theorem iteratedDeriv_exp_zero (j : ℕ) :
    iteratedDeriv j Complex.exp (0 : ℂ) / (j.factorial : ℂ) = 1 / (j.factorial : ℂ) := by
  have h : iteratedDeriv j Complex.exp (0 : ℂ) = 1 := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
    simp
  rw [h]

private theorem real_exp_eq_tsum_div_local (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ]
  exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x

private theorem snorm_ser_exp_le {n : ℕ} {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    {a : (Fin n → ℕ) → ℂ} (ha0 : a 0 = 0) {K : ℝ} (hK : 0 ≤ K)
    (ha : snorm T w (ser a) ≤ ENNReal.ofReal K) :
    snorm T w (ser (mixedCoefficientAnalytic Complex.exp a)) ≤ ENNReal.ofReal (Real.exp K) := by
  have hser : ser (mixedCoefficientAnalytic Complex.exp a) =
      scomp (fun j => (1 : ℂ) / (j.factorial : ℂ)) (ser a) := by
    rw [ser_mixedCoefficientAnalytic_local, ha0, map_zero, sub_zero]
    congr 1
    funext j
    exact iteratedDeriv_exp_zero j
  rw [hser]
  have hv := snorm_vcomp_le_local hT w
    (PowerSeries.mk fun j => MvPowerSeries.C ((1 : ℂ) / (j.factorial : ℂ))) (ser a)
  refine hv.trans ?_
  have hfac (j : ℕ) : 0 ≤ K ^ j / (j.factorial : ℝ) := by positivity
  calc
    (∑' j : ℕ, snorm T w (PowerSeries.coeff j
        (PowerSeries.mk fun j => (MvPowerSeries.C ((1 : ℂ) / (j.factorial : ℂ))))) *
          snorm T w (ser a) ^ j) ≤
        ∑' j : ℕ, ENNReal.ofReal (K ^ j / (j.factorial : ℝ)) := by
      refine ENNReal.tsum_le_tsum fun j => ?_
      rw [PowerSeries.coeff_mk]
      have hC : snorm T w (MvPowerSeries.C ((1 : ℂ) / (j.factorial : ℂ))) ≤
          (‖(1 : ℂ) / (j.factorial : ℂ)‖₊ : ℝ≥0∞) := by
        calc
          snorm T w (MvPowerSeries.C ((1 : ℂ) / (j.factorial : ℂ))) =
              (‖(1 : ℂ) / (j.factorial : ℂ)‖₊ : ℝ≥0∞) * snorm T w (1 : FastSeries n) := by
            rw [← mul_one (MvPowerSeries.C ((1 : ℂ) / (j.factorial : ℂ))),
              snorm_C_mul_local]
          _ ≤ (‖(1 : ℂ) / (j.factorial : ℂ)‖₊ : ℝ≥0∞) * 1 := by
            gcongr
            exact snorm_one_le T w
          _ = _ := mul_one _
      calc
        snorm T w (MvPowerSeries.C ((1 : ℂ) / (j.factorial : ℂ))) * snorm T w (ser a) ^ j ≤
            (‖(1 : ℂ) / (j.factorial : ℂ)‖₊ : ℝ≥0∞) * ENNReal.ofReal K ^ j := by
          exact mul_le_mul' hC (pow_le_pow_left' ha j)
        _ = ENNReal.ofReal (K ^ j / (j.factorial : ℝ)) := by
          have hnorm : (‖(1 : ℂ) / (j.factorial : ℂ)‖₊ : ℝ≥0∞) =
              ENNReal.ofReal (1 / (j.factorial : ℝ)) := by
            rw [← enorm_eq_nnnorm, ← ofReal_norm]
            congr 1
            rw [norm_div, norm_one, Complex.norm_natCast]
          rw [hnorm, ← ENNReal.ofReal_pow hK, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    _ = ENNReal.ofReal (∑' j : ℕ, K ^ j / (j.factorial : ℝ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hfac
        (Real.summable_pow_div_factorial K)]
    _ = ENNReal.ofReal (Real.exp K) := by
      rw [real_exp_eq_tsum_div_local]

private theorem snorm_eval_tsum_le {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0)
    (f : StateSeries n) (v : ℂ) :
    snorm T w (ser (fun μ => ∑' m : ℕ, cf (PowerSeries.coeff m f) μ * v ^ m)) ≤
      ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * ENNReal.ofReal ‖v‖ ^ m := by
  let term : ℕ → (Fin n →₀ ℕ) → ℝ≥0∞ := fun m d =>
    ({d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
      (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f)‖₊ : ℝ≥0∞) * expWeight w d) d) *
        ENNReal.ofReal ‖v‖ ^ m
  have hvnorm : ((‖v‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖v‖ := by
    rw [← enorm_eq_nnnorm, ofReal_norm]
  have hterm (d : Fin n →₀ ℕ) :
      {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d
            (ser (fun μ => ∑' m : ℕ, cf (PowerSeries.coeff m f) μ * v ^ m))‖₊ : ℝ≥0∞) *
              expWeight w d) d ≤
        ∑' m : ℕ, term m d := by
    by_cases hd : (⇑d : Fin n → ℕ) ∈ T
    · have hd' : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
      rw [Set.indicator_of_mem hd']
      dsimp only [term]
      have hcoeff : MvPowerSeries.coeff d
          (ser (fun μ => ∑' m : ℕ, cf (PowerSeries.coeff m f) μ * v ^ m)) =
          ∑' m : ℕ, cf (PowerSeries.coeff m f) (⇑d) * v ^ m := by
        simp only [ser, MvPowerSeries.coeff_apply]
      rw [hcoeff]
      have hsum : (‖∑' m : ℕ, cf (PowerSeries.coeff m f) (⇑d) * v ^ m‖₊ : ℝ≥0∞) ≤
          ∑' m : ℕ, (‖cf (PowerSeries.coeff m f) (⇑d) * v ^ m‖₊ : ℝ≥0∞) := by
        rw [← enorm_eq_nnnorm]
        simpa only [← enorm_eq_nnnorm] using
          (enorm_tsum_le_tsum_enorm
            (f := fun m : ℕ => cf (PowerSeries.coeff m f) (⇑d) * v ^ m))
      calc
        (‖∑' m : ℕ, cf (PowerSeries.coeff m f) (⇑d) * v ^ m‖₊ : ℝ≥0∞) * expWeight w d ≤
            (∑' m : ℕ, (‖cf (PowerSeries.coeff m f) (⇑d) * v ^ m‖₊ : ℝ≥0∞)) *
              expWeight w d := mul_le_mul_left hsum _
        _ = ∑' m : ℕ,
              ({d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
                (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f)‖₊ : ℝ≥0∞) *
                  expWeight w d) d) * ENNReal.ofReal ‖v‖ ^ m := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext m
          simp only [hd', Set.indicator_of_mem, ← hvnorm, nnnorm_mul, nnnorm_pow, cf]
          push_cast
          have hsymm : Finsupp.equivFunOnFinite.symm (⇑d) = d := by
            simpa using Finsupp.equivFunOnFinite.symm_apply_apply d
          rw [hsymm]
          ring
    · have hd' : d ∉ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
      rw [Set.indicator_of_notMem hd']
      exact bot_le
  calc
    snorm T w (ser (fun μ => ∑' m : ℕ, cf (PowerSeries.coeff m f) μ * v ^ m)) ≤
        ∑' d : Fin n →₀ ℕ, ∑' m : ℕ, term m d := by
      unfold snorm
      exact ENNReal.tsum_le_tsum hterm
    _ = ∑' m : ℕ, ∑' d : Fin n →₀ ℕ, term m d := ENNReal.tsum_comm
    _ = ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * ENNReal.ofReal ‖v‖ ^ m := by
      congr 1
      funext m
      simp [snorm, term, ENNReal.tsum_mul_right]

private theorem fastInputLog_scalar (S : MixedSpec) (c z : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (v : ℂ) (μ : MixedFastIndex S) :
    fastInputLog S μ ((c, z, η), v) = fastInputLog S μ ((c, 0, η), v) := rfl

private theorem mixedInputUnit_scalar (S : MixedSpec) (c z : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (v : ℂ) :
    mixedInputUnit (fastInputLog S) (c, z, η) v =
      mixedInputUnit (fastInputLog S) (c, 0, η) v := by
  funext μ
  unfold mixedInputUnit
  simp only [fastInputLog_scalar]

private theorem normalizedDeriv_inv_sub (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => (a - z)⁻¹) 0 / (m.factorial : ℂ) = (a ^ (m + 1))⁻¹ := by
  have hfun : (fun z : ℂ => (a - z)⁻¹) = (fun z : ℂ => ((-1 : ℂ) * z + a)⁻¹) := by
    funext z
    ring_nf
  rw [hfun, iteratedDeriv_eq_iterate, iter_deriv_inv_linear]
  simp only [mul_zero, zero_add]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hsign : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
    rw [← pow_add]
    have h2 : m + m = 2 * m := by ring
    rw [h2, pow_mul]
    norm_num
  have hexp : a ^ (-1 - (m : ℤ)) = (a ^ (m + 1))⁻¹ := by
    rw [show (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  rw [hexp]
  rw [show (-1 : ℂ) ^ m * (m.factorial : ℂ) * (-1 : ℂ) ^ m * (a ^ (m + 1))⁻¹ /
      (m.factorial : ℂ) = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (a ^ (m + 1))⁻¹ by
    field_simp [hm]]
  rw [hsign, one_mul]

private theorem taylorSeries_inputCoordinate_coeff (S : MixedSpec)
    {η : ComplexSpace S.ordinaryDimension} {c : ℂ} {v : ℂ}
    (κ : MixedFastIndex S) (m : ℕ) :
    cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
        mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ))) κ =
      (if m = 0 then v * ∫ s in (0 : ℝ)..1,
        mixedInputUnit (fastInputLog S) ((c, 0, η)) (v * (s : ℂ)) κ else 0)
      + (-(mixedCoefficientProduct (fun ν => mixedChartField S η ν 0)
          (fun ν => mixedInputUnit (fastInputLog S) ((c, 0, η)) 0 ν) κ)) *
        (((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹ := by
  rw [cf_coeff_taylorSeries]
  have hcoord : (fun z : ℂ => mixedInputCoordinate (fastInputLog S) (fastConstant S)
        (c, z, η) v κ) =
      fun z : ℂ => (v * ∫ s in (0 : ℝ)..1,
          mixedInputUnit (fastInputLog S) ((c, 0, η)) (v * (s : ℂ)) κ) +
        (-(mixedCoefficientProduct (fun ν => mixedChartField S η ν 0)
            (fun ν => mixedInputUnit (fastInputLog S) ((c, 0, η)) 0 ν) κ)) *
          (((mixedChartImbalance S κ : ℂ) + c) - z)⁻¹ := by
    funext z
    unfold mixedInputCoordinate fastConstant
    simp only [mixedInputUnit_scalar S c z η]
    ring
  rw [hcoord]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [iteratedDeriv_const_add hmpos,
      iteratedDeriv_const_mul_field]
    simp only [hm, ite_false, zero_add]
    rw [mul_div_assoc, normalizedDeriv_inv_sub]

private theorem cf_inputRhsSer_local (S : MixedSpec)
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

private lemma geom_partial_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ j ≤ 2 := by
  have hx1 : x ≠ 1 := by linarith
  rw [geom_sum_eq hx1 n]
  have hxn : 0 ≤ x ^ n := pow_nonneg hx0 n
  have hden : 0 < 1 - x := by linarith
  rw [show (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) by
    rw [show x ^ n - 1 = -(1 - x ^ n) by ring,
      show x - 1 = -(1 - x) by ring, neg_div_neg_eq]]
  have h1 : 1 - x ^ n ≤ 1 := by linarith
  have h2 : (1 - x ^ n) / (1 - x) ≤ 1 / (1 - x) := by gcongr
  have h3 : (1 : ℝ) / (1 - x) ≤ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  linarith

/-- At a large complex slope the coefficients of bounded fast degree of the input coordinate with the
balanced detuning substituted have a fixed weighted bound on the small state disk, with no sector
condition on the slope. Source: `08-mixed.tex:836–864,938–940,1094–1103`. -/
theorem fastInputSubstitution_norm_le_of_large_slope (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius / 16) {w : ℝ} (hw0 : 0 ≤ w) (hw : 4 * w ≤ S.profileRadius)
    {c : ℂ} {D : ℕ} (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
        S.stateRadius +
      4 * (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1)) +
      4 * S.field.bound * 2 ^ (S.left.count + S.right.count) ≤ ‖c‖)
    (μ : MixedFastIndex S) (hμ : additiveFastDegree μ ≤ D) :
    ‖mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S) (c, 0, η) v μ‖ *
        w ^ additiveFastDegree μ ≤
      Real.exp ((imbalanceGap (mixedRoomData S))⁻¹ *
          (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1)) +
        S.stateRadius / 8) * (S.stateRadius / 16 + 1) := by
  classical
  set n : ℕ := S.left.count + S.right.count with hn_def
  set T : Set (MixedFastIndex S) := degLE Set.univ D with hT_def
  set w' : ℝ≥0 := w.toNNReal with hw'_def
  have hw'coe : (w' : ℝ) = w := by
    rw [hw'_def]
    exact Real.coe_toNNReal w hw0
  have hw'4 : 4 * (w' : ℝ) ≤ S.profileRadius := by
    rw [hw'coe]
    exact hw
  set E : ℝ := 2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) with hE_def
  set M : ℝ := (imbalanceGap (mixedRoomData S))⁻¹ * E + S.stateRadius / 8 with hM_def
  set r : ℝ := S.stateRadius / 8 with hr_def
  have h2npos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hEpos : 0 < E := by
    rw [hE_def]
    exact mul_pos (mul_pos (mul_pos (by norm_num) S.field.bound_positive) h2npos)
      (by have := S.stateRadius_positive; positivity)
  have hB2npos : 0 < S.field.bound * 2 ^ n := mul_pos S.field.bound_positive h2npos
  have hγpos : 0 < (imbalanceGap (mixedRoomData S))⁻¹ :=
    inv_pos.mpr (imbalanceGap_pos (mixedRoomData S))
  have hMnn : 0 ≤ M := by
    rw [hM_def, hr_def]
    exact add_nonneg (mul_nonneg hγpos.le hEpos.le)
      (div_nonneg S.stateRadius_positive.le (by norm_num))
  have hrpos : 0 < r := by
    rw [hr_def]
    exact div_pos S.stateRadius_positive (by norm_num)
  have hT : IsLowerSet T := by
    rw [hT_def]
    exact isLowerSet_degLE (by intro a b hab ha; trivial) D
  have hterm1pos : 0 < 32 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) / S.stateRadius := by
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by norm_num) S.field.bound_positive) h2npos)
        (by have := S.stateRadius_positive; positivity)
    · exact S.stateRadius_positive
  have hbig' : 32 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) / S.stateRadius +
      4 * E + 4 * (S.field.bound * 2 ^ n) ≤ ‖c‖ := by
    simpa [hE_def, mul_assoc, mul_comm, mul_left_comm] using hbig
  have hbigInput : 32 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) / S.stateRadius ≤ ‖c‖ := by
    linarith [hbig', hEpos, hB2npos]
  have hc : 0 < ‖c‖ := lt_of_lt_of_le hterm1pos hbigInput
  have h4E : 4 * E ≤ ‖c‖ := by linarith [hbig', hB2npos]
  have h4B : 4 * (S.field.bound * 2 ^ n) ≤ ‖c‖ := by linarith [hbig', hEpos]
  have hinput := inputSer_norm_le_of_large_slope S h hη (w := w') hw'4 hD hbigInput
  have hderiv1 : jnorm T w' (S.stateRadius / 8).toNNReal
      (PowerSeries.derivative (inputSer S (c, 0, η))) ≤ 1 := by
    simpa [T] using hinput.1
  have hrow0 : snorm T w' (PowerSeries.coeff 0 (inputSer S (c, 0, η))) ≤
      ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ * E) := by
    simpa [T, E] using hinput.2.1
  have hrhs0 : snorm T w' (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) ≤
      ENNReal.ofReal E := by
    simpa [T, E] using hinput.2.2
  have hr'ENN : (((S.stateRadius / 8).toNNReal : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (S.stateRadius / 8) := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hrpos.le]
  have hjnormM : jnorm T w' (S.stateRadius / 8).toNNReal (inputSer S (c, 0, η)) ≤
      ENNReal.ofReal M := by
    have h := jnorm_inputSer_le (x := (c, 0, η)) T w' (S.stateRadius / 8).toNNReal
    calc jnorm T w' (S.stateRadius / 8).toNNReal (inputSer S (c, 0, η)) ≤
        snorm T w' (PowerSeries.coeff 0 (inputSer S (c, 0, η))) +
          (((S.stateRadius / 8).toNNReal : ℝ≥0) : ℝ≥0∞) *
            jnorm T w' (S.stateRadius / 8).toNNReal
              (PowerSeries.derivative (inputSer S (c, 0, η))) := h
      _ ≤ ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ * E) +
            ENNReal.ofReal (S.stateRadius / 8) * 1 := by
          refine add_le_add hrow0 ?_
          rw [hr'ENN]
          exact mul_le_mul_right hderiv1 _
      _ = ENNReal.ofReal M := by
          rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity), hM_def, hr_def]
  -- weight parameter for the field row
  set q : ℝ≥0 := (2 * (w' : ℝ) / S.profileRadius).toNNReal with hq_def
  have hqreal : (q : ℝ) = 2 * (w' : ℝ) / S.profileRadius :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg w'))
      S.profileRadius_positive.le)
  have hqleR : 2 * (w' : ℝ) / S.profileRadius ≤ 1 / 2 := by
    apply (div_le_iff₀ S.profileRadius_positive).2
    nlinarith [hw'4]
  have hqle : q ≤ (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [hqreal]
    exact hqleR
  have hq1 : q < 1 := lt_of_le_of_lt hqle (by norm_num)
  have hqEle : (q : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) := by
    simpa using (ENNReal.coe_le_coe.mpr hqle)
  have hqtop : (q : ℝ≥0∞) < ⊤ := lt_of_le_of_lt hqEle (by norm_num)
  have hden : (1 : ℝ≥0∞) / 2 ≤ 1 - (q : ℝ≥0∞) := by
    rw [ENNReal.le_sub_iff_add_le_right (ne_of_lt hqtop) (hqEle.trans (by norm_num))]
    calc (1 : ℝ≥0∞) / 2 + (q : ℝ≥0∞) ≤ 1 / 2 + 1 / 2 := by gcongr
      _ = 1 := ENNReal.add_halves 1
  have hinv : (1 - (q : ℝ≥0∞))⁻¹ ≤ 2 := by
    calc _ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := by gcongr
      _ = 2 := by norm_num
  have hδ : ((1 - (q : ℝ≥0∞))⁻¹) ^ n - 1 ≤ (2 : ℝ≥0∞) ^ n := by
    calc _ ≤ ((1 - (q : ℝ≥0∞))⁻¹) ^ n := tsub_le_self
      _ ≤ _ := pow_le_pow_left' hinv n
  have hBnn : ((S.field.bound.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal S.field.bound := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ S.field.bound_positive.le]
  have hg0 : snorm T w' (ser (fun ν => mixedChartField S η ν 0)) ≤ ENNReal.ofReal E := by
    have he : ser (fun ν => mixedChartField S η ν 0) = PowerSeries.coeff 0 (fieldSer S η) := by
      rw [fieldSer_coeff_zero h hη]
    rw [he]
    calc snorm T w' (PowerSeries.coeff 0 (fieldSer S η)) ≤
        ((S.field.bound.toNNReal : ℝ≥0) : ℝ≥0∞) *
          (((2 / S.stateRadius).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 0 *
            (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) :=
          snorm_fieldSer_le S h hη T w' q hqreal hq1 0
      _ ≤ ENNReal.ofReal (S.field.bound * 2 ^ n) := by
          rw [pow_zero, mul_one, hBnn]
          calc ENNReal.ofReal S.field.bound *
                (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) ≤
              ENNReal.ofReal S.field.bound * (2 : ℝ≥0∞) ^ n := by gcongr
            _ = ENNReal.ofReal (S.field.bound * 2 ^ n) := by
                rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
                  ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num),
                  ← ENNReal.ofReal_mul S.field.bound_positive.le]
      _ ≤ ENNReal.ofReal E := by
          apply ENNReal.ofReal_le_ofReal
          rw [hE_def]
          have hfac : 1 ≤ 2 * (2 / S.stateRadius + 1) := by
            have h : 0 < 2 / S.stateRadius :=
              div_pos (by norm_num) S.stateRadius_positive
            linarith
          calc S.field.bound * 2 ^ n ≤ S.field.bound * 2 ^ n * (2 * (2 / S.stateRadius + 1)) := by
                have h := hB2npos
                nlinarith [hfac, h]
            _ = 2 * S.field.bound * 2 ^ n * (2 / S.stateRadius + 1) := by ring
  let a0 : (Fin n → ℕ) → ℂ := fun ν => fastInputCoeff S c η ν 0
  have hunit0_eq : (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) 0 ν) =
      mixedCoefficientAnalytic Complex.exp a0 := by
    funext ν
    unfold mixedInputUnit
    congr 1
    funext κ
    show fastInputLog S κ ((c, 0, η), 0) = a0 κ
    rw [fastInputLog_at_zero]
  have ha0 : a0 0 = 0 := by
    simp [a0, fastInputCoeff_zero]
  have hrow0ser : ser a0 = PowerSeries.coeff 0 (inputSer S (c, 0, η)) := by
    apply ser_ext
    intro ν
    rw [cf_ser, cf_inputSer]
  have hunit0 : snorm T w' (ser (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) 0 ν)) ≤
      ENNReal.ofReal (Real.exp M) := by
    rw [hunit0_eq]
    have hpre : snorm T w' (ser a0) ≤
        ENNReal.ofReal ((imbalanceGap (mixedRoomData S))⁻¹ * E) := by
      rw [hrow0ser]
      exact hrow0
    have hexp : ENNReal.ofReal (Real.exp ((imbalanceGap (mixedRoomData S))⁻¹ * E)) ≤
        ENNReal.ofReal (Real.exp M) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [hM_def]
      linarith [hrpos]
    exact (snorm_ser_exp_le (T := T) hT w' ha0
      (K := (imbalanceGap (mixedRoomData S))⁻¹ * E)
      (mul_nonneg hγpos.le hEpos.le) hpre).trans hexp
  let unit0 : FastSeries n := ser (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) 0 ν)
  let Pser : FastSeries n := ser (fun κ => mixedCoefficientProduct
    (fun ν => mixedChartField S η ν 0)
    (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) 0 ν) κ)
  have hP_eq : Pser = ser (fun ν => mixedChartField S η ν 0) * unit0 := by
    apply ser_ext
    intro μ
    rw [cf_ser]
    exact mixedCoefficientProduct_eq_cf _ _ μ
  have hP : snorm T w' Pser ≤ ENNReal.ofReal (E * Real.exp M) := by
    rw [hP_eq]
    calc snorm T w' (ser (fun ν => mixedChartField S η ν 0) * unit0) ≤
        snorm T w' (ser (fun ν => mixedChartField S η ν 0)) *
          snorm T w' unit0 := snorm_mul_le hT w' _ _
      _ ≤ ENNReal.ofReal E * ENNReal.ofReal (Real.exp M) :=
          mul_le_mul' hg0 hunit0
      _ = ENNReal.ofReal (E * Real.exp M) := by
          rw [ENNReal.ofReal_mul hEpos.le]
  let Pfun : (Fin n → ℕ) → ℂ := fun κ => mixedCoefficientProduct
    (fun ν => mixedChartField S η ν 0)
    (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) 0 ν) κ
  have hPser_val : Pser = ser Pfun := rfl
  let G : ℕ → FastSeries n := fun m =>
    ser (fun κ => -Pfun κ * (((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹)
  have hGm (m : ℕ) :
      snorm T w' (G m) ≤ ENNReal.ofReal ((2 / ‖c‖) ^ (m + 1)) * snorm T w' Pser := by
    refine (snorm_le_of_coeff_le (T := T) (w := w') (s := G m) (t := Pser)
      (K := ((2 / ‖c‖) ^ (m + 1)).toNNReal) ?_).trans ?_
    · intro κ hκ
      have hκD : (additiveFastDegree κ : ℝ) ≤ D := by
        exact_mod_cast hκ.2
      have himb : ‖(mixedChartImbalance S κ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) * D := by
        have h := norm_imbW_le_degree_local S κ
        have hΛ : 0 ≤ (fastImbalanceSize S : ℝ) := NNReal.coe_nonneg _
        calc ‖(mixedChartImbalance S κ : ℂ)‖ = ‖imbW S κ‖ := by simp [imbW]
          _ ≤ (fastImbalanceSize S : ℝ) * additiveFastDegree κ := h
          _ ≤ (fastImbalanceSize S : ℝ) * D := mul_le_mul_of_nonneg_left hκD hΛ
      have hΔhalf : ‖(mixedChartImbalance S κ : ℂ)‖ ≤ ‖c‖ / 2 := by
        have h2 : 2 * (fastImbalanceSize S : ℝ) * (additiveFastDegree κ : ℝ) ≤ ‖c‖ := by
          have : (additiveFastDegree κ : ℝ) ≤ D := hκD
          nlinarith [hD, NNReal.coe_nonneg (fastImbalanceSize S)]
        nlinarith [himb, h2]
      have hcpos : 0 < ‖c‖ := hc
      have ha : ‖c‖ / 2 ≤ ‖(mixedChartImbalance S κ : ℂ) + c‖ := by
        have h3 := norm_sub_le ((mixedChartImbalance S κ : ℂ) + c)
          (mixedChartImbalance S κ : ℂ)
        have h4 : (mixedChartImbalance S κ : ℂ) + c - (mixedChartImbalance S κ : ℂ) = c := by
          ring
        rw [h4] at h3
        linarith [h3, hΔhalf]
      have hapos : 0 < ‖(mixedChartImbalance S κ : ℂ) + c‖ :=
        lt_of_lt_of_le (div_pos hc (by norm_num)) ha
      have hinvle : ‖(((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹‖ ≤
          (2 / ‖c‖) ^ (m + 1) := by
        rw [norm_inv, norm_pow, ← inv_pow]
        have h2c : 0 < ‖c‖ / 2 := div_pos hc (by norm_num)
        have hle : ‖(mixedChartImbalance S κ : ℂ) + c‖⁻¹ ≤ (‖c‖ / 2)⁻¹ := by
          rw [inv_le_inv₀ hapos h2c]
          exact ha
        calc (‖(mixedChartImbalance S κ : ℂ) + c‖⁻¹) ^ (m + 1) ≤
              ((‖c‖ / 2)⁻¹) ^ (m + 1) :=
              pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hle (m + 1)
          _ = (2 / ‖c‖) ^ (m + 1) := by
              congr 1
              field_simp
      show ‖-Pfun κ * (((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹‖ ≤
        (((2 / ‖c‖) ^ (m + 1)).toNNReal : ℝ) * ‖Pfun κ‖
      calc ‖-Pfun κ * (((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹‖ =
          ‖Pfun κ‖ * ‖(((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹‖ := by
            rw [norm_mul, norm_neg]
        _ ≤ ‖Pfun κ‖ * (2 / ‖c‖) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hinvle (norm_nonneg _)
        _ = (((2 / ‖c‖) ^ (m + 1)).toNNReal : ℝ) * ‖Pfun κ‖ := by
            rw [Real.coe_toNNReal _ (by positivity)]
            ring
    · rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (by positivity)]
  have hunit_gen : ∀ z : ℂ, ∀ u : ℂ, ‖u‖ ≤ S.stateRadius / 16 →
      snorm T w' (ser (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) u ν)) ≤
        ENNReal.ofReal (Real.exp M) := by
    intro z u hu
    have hu_r : ‖u‖ ≤ S.stateRadius / 8 := by
      rw [hr_def] at *
      linarith
    have hlog_eq : (fun ν => fastInputLog S ν ((c, 0, η), u)) =
        fun ν => ∑' m : ℕ, cf (PowerSeries.coeff m (inputSer S (c, 0, η))) ν * u ^ m := by
      funext ν
      unfold fastInputLog
      congr 1
      funext m
      rw [cf_inputSer]
    have hlogbound : snorm T w' (ser (fun ν => fastInputLog S ν ((c, 0, η), u))) ≤
        ENNReal.ofReal M := by
      rw [hlog_eq]
      refine (snorm_eval_tsum_le T w' (inputSer S (c, 0, η)) u).trans ?_
      calc (∑' m : ℕ, snorm T w' (PowerSeries.coeff m (inputSer S (c, 0, η))) *
            ENNReal.ofReal ‖u‖ ^ m) ≤
          jnorm T w' (S.stateRadius / 8).toNNReal (inputSer S (c, 0, η)) := by
            refine ENNReal.tsum_le_tsum fun m => ?_
            have hu' : ENNReal.ofReal ‖u‖ ≤
                (((S.stateRadius / 8).toNNReal : ℝ≥0) : ℝ≥0∞) := by
              rw [hr'ENN]
              exact ENNReal.ofReal_le_ofReal hu_r
            exact mul_le_mul_right (pow_le_pow_left' hu' m) _
        _ ≤ ENNReal.ofReal M := hjnormM
    have hlogz : (fun ν => fastInputLog S ν ((c, 0, η), u)) 0 = 0 := by
      unfold fastInputLog
      simp [fastInputCoeff_zero]
    have hunit_eq : (fun ν => mixedInputUnit (fastInputLog S) (c, 0, η) u ν) =
        mixedCoefficientAnalytic Complex.exp
          (fun ν => fastInputLog S ν ((c, 0, η), u)) := by
      funext ν
      rfl
    rw [hunit_eq]
    exact snorm_ser_exp_le hT w' hlogz hMnn hlogbound
  have hbeta : snorm T w' (ser (fun ν => fastBeta S ν (c, 0, η))) ≤ ENNReal.ofReal E := by
    refine (snorm_le_of_coeff_le (T := T) (w := w')
      (s := ser (fun ν => fastBeta S ν (c, 0, η)))
      (t := PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) (K := 1) ?_).trans ?_
    · intro ν hν
      have hle : ‖fastBeta S ν (c, 0, η)‖ ≤
          ‖cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) ν‖ := by
        by_cases hb : ν ≠ 0 ∧ mixedChartImbalance S ν = 0
        · rw [fastBeta, if_pos hb, cf_inputRhsSer_local, norm_neg]
        · rw [fastBeta, if_neg hb, norm_zero]
          exact norm_nonneg _
      simpa [cf_ser] using hle
    · simpa using hrhs0
  let Iser : FastSeries n := ser (fun κ =>
    v * ∫ s in (0 : ℝ)..1, mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) κ)
  have hIser_cf : cf Iser μ = v * ∫ s in (0 : ℝ)..1,
      mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) μ := by
    simp [Iser, cf_ser]
  -- coefficient identity for the Taylor rows of the input coordinate
  have hcoeff_m (m : ℕ) (κ : MixedFastIndex S) :
      cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
          mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ))) κ =
        (if m = 0 then v * ∫ s in (0 : ℝ)..1,
          mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) κ else 0)
        + (-Pfun κ) * (((mixedChartImbalance S κ : ℂ) + c) ^ (m + 1))⁻¹ :=
    taylorSeries_inputCoordinate_coeff S κ m
  have hseries0 : PowerSeries.coeff 0 (taylorSeries (fun κ z =>
      mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) = Iser + G 0 := by
    apply ser_ext
    intro κ
    rw [cf_add', cf_ser, cf_ser, hcoeff_m 0 κ]
    simp [G]
  have hseries_m (m : ℕ) (hm : m ≠ 0) : PowerSeries.coeff m (taylorSeries (fun κ z =>
      mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) = G m := by
    apply ser_ext
    intro κ
    rw [cf_ser, hcoeff_m m κ, if_neg hm]
    simp [G]
  have hvcomp : cf (vcomp (taylorSeries (fun κ z =>
        mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ))
      (ser (fun ν => fastBeta S ν (c, 0, η)))) μ =
      ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
        cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
          mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
            ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ := by
    simp only [vcomp, cf, MvPowerSeries.coeff_apply, Finsupp.coe_equivFunOnFinite_symm]
  have hpoint (m : ℕ) (hm : m ∈ Finset.range (additiveFastDegree μ + 1)) :
      ‖cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
          mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
            ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ ≤
        (if m = 0 then ‖cf Iser μ‖ else 0) +
          ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [hseries0, pow_zero, mul_one, cf_add', if_pos rfl]
      rw [mul_one]
      exact norm_add_le _ _
    · rw [hseries_m m hm0, if_neg hm0, zero_add]
  have hsplit : ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
        ‖cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
          mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
            ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ ≤
      (‖cf Iser μ‖ + ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
        ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖) * w ^ additiveFastDegree μ := by
    rw [add_mul, Finset.sum_mul]
    have him : ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
        (if m = 0 then ‖cf Iser μ‖ else 0) * w ^ additiveFastDegree μ =
        ‖cf Iser μ‖ * w ^ additiveFastDegree μ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm0
        simp [hm0]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    calc ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
          ‖cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
            mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
              ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ ≤
        ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
          ((if m = 0 then ‖cf Iser μ‖ else 0) +
            ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖) *
              w ^ additiveFastDegree μ :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hpoint m hm)
            (pow_nonneg hw0 (additiveFastDegree μ))
      _ = (∑ m ∈ Finset.range (additiveFastDegree μ + 1),
            (if m = 0 then ‖cf Iser μ‖ else 0) * w ^ additiveFastDegree μ) +
          ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
            ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ *
              w ^ additiveFastDegree μ := by
          simp only [add_mul, Finset.sum_add_distrib]
      _ = ‖cf Iser μ‖ * w ^ additiveFastDegree μ +
          ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
            ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ *
              w ^ additiveFastDegree μ := by rw [him]
  let Km : ℕ → ℝ := fun m => (2 / ‖c‖) ^ (m + 1) * (E * Real.exp M) * E ^ m
  have hKm_nonneg (m : ℕ) : 0 ≤ Km m := by
    dsimp [Km]
    have : 0 ≤ 2 / ‖c‖ := div_nonneg (by norm_num) (norm_nonneg c)
    positivity
  have htermK (m : ℕ) :
      ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ ≤
        Km m := by
    have hμT : μ ∈ T := ⟨trivial, hμ⟩
    have hsnorm_le : snorm T w' (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) ≤
        ENNReal.ofReal (Km m) := by
      calc snorm T w' (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) ≤
          snorm T w' (G m) * snorm T w' (ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) :=
            snorm_mul_le hT w' _ _
        _ ≤ (ENNReal.ofReal ((2 / ‖c‖) ^ (m + 1)) * snorm T w' Pser) *
              (ENNReal.ofReal E) ^ m := by
            refine mul_le_mul' (hGm m) ?_
            calc snorm T w' (ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) ≤
                snorm T w' (ser (fun ν => fastBeta S ν (c, 0, η))) ^ m :=
                  snorm_pow_le hT w' _ m
              _ ≤ (ENNReal.ofReal E) ^ m := pow_le_pow_left' hbeta m
        _ ≤ (ENNReal.ofReal ((2 / ‖c‖) ^ (m + 1)) * ENNReal.ofReal (E * Real.exp M)) *
              (ENNReal.ofReal E) ^ m := by gcongr
        _ = ENNReal.ofReal (Km m) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hEpos.le,
              ← ENNReal.ofReal_mul (by positivity)]
    have hreal := coeff_le_snorm T w' (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) hμT
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hreal.trans hsnorm_le)
    have hLHS : ((‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖₊ : ℝ≥0∞) *
        (w' : ℝ≥0∞) ^ additiveFastDegree μ).toReal =
        ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ := by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, hw'coe]
      simp
    rwa [hLHS, ENNReal.toReal_ofReal (hKm_nonneg m)] at hmono
  have htail : ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
        ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ ≤
      4 * E * Real.exp M / ‖c‖ := by
    have hx0 : 0 ≤ 2 * E / ‖c‖ := div_nonneg (by positivity) (norm_nonneg c)
    have hx2 : 2 * E / ‖c‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]
      linarith [h4E]
    have hfac : ∀ m : ℕ, Km m = (E * Real.exp M * (2 / ‖c‖)) * (2 * E / ‖c‖) ^ m := by
      intro m
      dsimp [Km]
      rw [show (2 / ‖c‖) = 2 * ‖c‖⁻¹ by field_simp,
        show (2 * E / ‖c‖) = 2 * E * ‖c‖⁻¹ by field_simp]
      ring
    calc ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
          ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ ≤
        ∑ m ∈ Finset.range (additiveFastDegree μ + 1), Km m :=
          Finset.sum_le_sum fun m _ => htermK m
      _ = (E * Real.exp M * (2 / ‖c‖)) *
            ∑ m ∈ Finset.range (additiveFastDegree μ + 1), (2 * E / ‖c‖) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hfac m]
      _ ≤ (E * Real.exp M * (2 / ‖c‖)) * 2 := by
          gcongr
          exact geom_partial_le_two hx0 hx2 _
      _ = 4 * E * Real.exp M / ‖c‖ := by
          field_simp
          ring
  have hIbound : ‖cf Iser μ‖ * w ^ additiveFastDegree μ ≤
      (S.stateRadius / 16) * Real.exp M := by
    by_cases hwK : w ^ additiveFastDegree μ = 0
    · rw [hwK, mul_zero]
      exact mul_nonneg (div_nonneg S.stateRadius_positive.le (by norm_num))
        (Real.exp_pos M).le
    · have hwKpos : 0 < w ^ additiveFastDegree μ :=
        lt_of_le_of_ne (pow_nonneg hw0 _) (Ne.symm hwK)
      have hint : ‖cf Iser μ‖ ≤ ‖v‖ * Real.exp M / w ^ additiveFastDegree μ := by
        rw [hIser_cf, norm_mul]
        have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
            ‖mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) μ‖ ≤
              Real.exp M / w ^ additiveFastDegree μ := by
          intro s hs
          have hs0 : 0 < s := by simpa using hs.1
          have hs1 : s ≤ 1 := by simpa using hs.2
          have hsabs : ‖(s : ℂ)‖ = s := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
          have hvs : ‖v * (s : ℂ)‖ ≤ S.stateRadius / 16 := by
            rw [norm_mul, hsabs]
            calc ‖v‖ * s ≤ (S.stateRadius / 16) * s :=
                  mul_le_mul_of_nonneg_right hv.le (le_of_lt hs0)
              _ ≤ (S.stateRadius / 16) * 1 :=
                  mul_le_mul_of_nonneg_left hs1
                    (div_nonneg S.stateRadius_positive.le (by norm_num))
              _ = S.stateRadius / 16 := by ring
          have hun := hunit_gen 0 (v * (s : ℂ)) hvs
          have hμT : μ ∈ T := ⟨trivial, hμ⟩
          have hcl := coeff_le_snorm T w' (ser (fun ν =>
            mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) ν)) hμT
          have hclR : ‖mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) μ‖ *
              w ^ additiveFastDegree μ ≤ Real.exp M := by
            have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcl.trans hun)
            have hLHS : ((‖cf (ser (fun ν =>
                mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) ν)) μ‖₊ : ℝ≥0∞) *
                (w' : ℝ≥0∞) ^ additiveFastDegree μ).toReal =
                ‖mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) μ‖ *
                  w ^ additiveFastDegree μ := by
              simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, hw'coe,
                cf_ser, coe_nnnorm]
            rwa [hLHS, ENNReal.toReal_ofReal (Real.exp_pos M).le] at hmono
          rw [le_div_iff₀ hwKpos]
          exact hclR
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1) (C := Real.exp M / w ^ additiveFastDegree μ)
          (f := fun s : ℝ =>
            mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) μ) hbound
        calc ‖v‖ * ‖∫ s in (0 : ℝ)..1,
              mixedInputUnit (fastInputLog S) (c, 0, η) (v * (s : ℂ)) μ‖ ≤
              ‖v‖ * (Real.exp M / w ^ additiveFastDegree μ) :=
                mul_le_mul_of_nonneg_left (by simpa using hint) (norm_nonneg v)
          _ = ‖v‖ * Real.exp M / w ^ additiveFastDegree μ := by ring
      calc ‖cf Iser μ‖ * w ^ additiveFastDegree μ ≤
            (‖v‖ * Real.exp M / w ^ additiveFastDegree μ) * w ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_right hint (pow_nonneg hw0 _)
        _ = ‖v‖ * Real.exp M := by field_simp
        _ ≤ (S.stateRadius / 16) * Real.exp M :=
            mul_le_mul_of_nonneg_right hv.le (Real.exp_pos M).le
  have hmain : ‖cf (vcomp (taylorSeries (fun κ z =>
        mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ))
      (ser (fun ν => fastBeta S ν (c, 0, η)))) μ‖ * w ^ additiveFastDegree μ ≤
      (S.stateRadius / 16) * Real.exp M + 4 * E * Real.exp M / ‖c‖ := by
    rw [hvcomp]
    calc ‖∑ m ∈ Finset.range (additiveFastDegree μ + 1),
          cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
            mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
              ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ ≤
        (∑ m ∈ Finset.range (additiveFastDegree μ + 1),
          ‖cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
            mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
              ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖) * w ^ additiveFastDegree μ := by
          exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hw0 _)
      _ = ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
          ‖cf (PowerSeries.coeff m (taylorSeries (fun κ z =>
            mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)) *
              ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ * w ^ additiveFastDegree μ := by
          rw [Finset.sum_mul]
      _ ≤ (‖cf Iser μ‖ + ∑ m ∈ Finset.range (additiveFastDegree μ + 1),
            ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖) *
              w ^ additiveFastDegree μ := hsplit
      _ = ‖cf Iser μ‖ * w ^ additiveFastDegree μ +
            (∑ m ∈ Finset.range (additiveFastDegree μ + 1),
              ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖) *
                w ^ additiveFastDegree μ := by ring
      _ ≤ (S.stateRadius / 16) * Real.exp M +
            (∑ m ∈ Finset.range (additiveFastDegree μ + 1),
              ‖cf (G m * ser (fun ν => fastBeta S ν (c, 0, η)) ^ m) μ‖ *
                w ^ additiveFastDegree μ) := by
          rw [Finset.sum_mul]
          exact add_le_add hIbound le_rfl
      _ ≤ (S.stateRadius / 16) * Real.exp M + 4 * E * Real.exp M / ‖c‖ :=
          add_le_add le_rfl htail
  have hsubst : mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S)
      (fastBeta S) (c, 0, η) v μ =
      cf (vcomp (taylorSeries (fun κ z =>
        mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ))
        (ser (fun ν => fastBeta S ν (c, 0, η)))) μ :=
    mixedStateComposition_eq_cf S
      (fun κ z => mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ)
      (φ := fun ν => fastBeta S ν (c, 0, η)) (by simp [fastBeta]) μ
  rw [hsubst]
  refine hmain.trans ?_
  have hsmall : 4 * E / ‖c‖ ≤ 1 := by
    rw [div_le_one hc]
    exact h4E
  calc (S.stateRadius / 16) * Real.exp M + 4 * E * Real.exp M / ‖c‖ =
      Real.exp M * (S.stateRadius / 16 + 4 * E / ‖c‖) := by ring
    _ ≤ Real.exp M * (S.stateRadius / 16 + 1) := by
        gcongr
    _ = Real.exp ((imbalanceGap (mixedRoomData S))⁻¹ *
           (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
             (2 / S.stateRadius + 1)) + S.stateRadius / 8) *
           (S.stateRadius / 16 + 1) := by rw [hM_def, hE_def]


end Hilbert16.MixedLayers
