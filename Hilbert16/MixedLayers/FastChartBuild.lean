import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastJointInverse
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastMeromorphic
import Hilbert16.MixedLayers.Pending.FastBetaAnalytic
import Hilbert16.MixedLayers.Pending.FastConstantAnalytic
import Hilbert16.MixedLayers.Pending.FastConstantEquation
import Hilbert16.MixedLayers.Pending.FastFiberAnalytic
import Hilbert16.MixedLayers.Pending.FastFiberEquation
import Hilbert16.MixedLayers.Pending.FastFiberFactor
import Hilbert16.MixedLayers.Pending.FastGraphAnalytic
import Hilbert16.MixedLayers.Pending.FastGraphEquation
import Hilbert16.MixedLayers.Pending.FastInputBound
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.FastInputLogAnalytic
/-!
# The fast-damping charts of one room

Each cutoff pair gives the restriction of the universal arrays to its charge
quotients; all chart identities hold on the pole-free domain of that pair.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : MixedSpec}

/-- The chart of a cutoff pair: the universal arrays restricted to its charge
quotients. -/
def fastChart (h : S.damped = true) (R : FastChartRoom S) (N M : ℕ) (hN : 1 ≤ N)
    (hM : 1 ≤ M) : MixedFastChart S N M R.amplitude R.stateRadius R.parameterRadius where
  graph := leftTrunc S N (fastGraph S)
  inputLog := rightTruncState S N (fastInputLog S)
  beta := leftTrunc S N (fastBeta S)
  inputConstant := rightTrunc S N (fastConstant S)
  fiber m := leftTrunc S N (fastFiber S m)
  reducedFiber m := leftTrunc S N (fastReducedFiber S m)
  graph_support μ x hA := by simp [leftTrunc, hA]
  input_support μ x v hB := by simp [rightTruncState, hB]
  beta_support μ x hμ := by
    unfold leftTrunc fastBeta
    rcases hμ with hμ | hμ | hμ
    · simp [hμ]
    · simp [hμ]
    · simp [hμ]
  constant_support μ x hB := by simp [rightTrunc, hB]
  fiber_support m μ x hA := by simp [leftTrunc, hA]
  graph_zero x := by simp [leftTrunc, fastGraph_zero]
  input_zero x v := by simp [rightTruncState, fastInputLog, fastInputCoeff_zero]
  input_balanced μ x hbal := by
    simp [rightTruncState, fastInputLog_at_zero, fastInputCoeff_balanced_zero _ _ hbal]
  scalar_independent μ c β β' η v _ _ _ := ⟨rfl, rfl, rfl⟩
  graph_analytic μ := by
    by_cases hA : mixedChartLeftCharge S μ < N
    · rw [leftTrunc_of_lt hA]
      exact (fastGraph_analytic S h R.four_parameter_le μ hA).mono
        (mixedFastChartDomain_subset_base S N M _)
    · rw [leftTrunc_of_not_lt hA]
      exact analyticOnNhd_const
  input_analytic μ := by
    by_cases hB : mixedChartRightCharge S μ < N
    · rw [rightTruncState_of_lt hB]
      refine (fastInputLog_analytic S h R μ hB).mono ?_
      intro y hy
      exact ⟨mixedFastChartDomain_subset_base S N M _ hy.1, by
        have := R.state_positive
        linarith [hy.2]⟩
    · rw [rightTruncState_of_not_lt hB]
      exact analyticOnNhd_const
  beta_analytic μ := by
    by_cases hA : mixedChartLeftCharge S μ < N
    · rw [leftTrunc_of_lt hA]
      exact (fastBeta_analytic S h R.four_parameter_le μ hA).mono
        (mixedFastChartDomain_subset_base S N M _)
    · rw [leftTrunc_of_not_lt hA]
      exact analyticOnNhd_const
  constant_analytic μ := by
    by_cases hB : mixedChartRightCharge S μ < N
    · rw [rightTrunc_of_lt hB]
      exact fastConstant_analytic S h R.four_parameter_le hM μ hB
    · rw [rightTrunc_of_not_lt hB]
      exact analyticOnNhd_const
  fiber_analytic m hm hmM μ := by
    by_cases hA : mixedChartLeftCharge S μ < N
    · rw [leftTrunc_of_lt hA]
      exact fastFiber_analytic S h R hm hmM μ hA
    · rw [leftTrunc_of_not_lt hA]
      exact analyticOnNhd_const
  graph_equation μ x hx hA :=
    fastGraph_equation S h R.four_parameter_le μ x (mixedFastChartDomain_subset_base S N M _ hx) hA
  input_equation μ x v hx hv hB :=
    fastInputLog_equation S h R μ x (mixedFastChartDomain_subset_base S N M _ hx) hv hB
  beta_output μ x hx hA hbal :=
    fastBeta_output S h R.four_parameter_le μ x (mixedFastChartDomain_subset_base S N M _ hx) hA hbal
  constant_equation μ x hx hB := fastConstant_equation S h hM μ x hx hB
  linear_normalization μ x hx hA hB :=
    fastLinear_normalization S h R μ x (mixedFastChartDomain_subset_base S N M _ hx) hA hB
  linear_equation μ x hx hA :=
    fastLinear_equation S h R.four_parameter_le μ x (mixedFastChartDomain_subset_base S N M _ hx) hA
  fiber_factorization m μ x hm _ _ hA := fastFiber_factorization S h hm μ x hA
  fiber_equation m μ x hm hmM hx hA := fastFiber_equation S h hm hmM μ x hx hA
  joint_inverse m μ x hmM hx hA hB := fastJoint_inverse S h R hM hmM μ x hx hA hB
  graphMajorant := R.graphMajorant
  inputMajorant μ := 2 * R.inputMajorant μ
  betaMajorant := R.betaMajorant
  majorants_nonnegative μ := ⟨(R.majorants_nonnegative μ).1, by
    have := (R.majorants_nonnegative μ).2
    linarith⟩
  graph_bound μ x hx := by
    by_cases hA : mixedChartLeftCharge S μ < N
    · rw [leftTrunc_of_lt hA]
      exact R.graph_bound N μ x (mixedFastChartDomain_subset_base S N M _ hx) hA
    · rw [leftTrunc_of_not_lt hA]
      simpa using (R.majorants_nonnegative μ).1
  input_bound μ x v hx hv := by
    by_cases hB : mixedChartRightCharge S μ < N
    · rw [rightTruncState_of_lt hB]
      exact fastInputLog_bound S R μ x (mixedFastChartDomain_subset_base S N M _ hx) hB hv
    · rw [rightTruncState_of_not_lt hB]
      have := (R.majorants_nonnegative μ).2
      simp only [norm_zero]
      linarith
  beta_bound μ x hx := by
    by_cases hA : mixedChartLeftCharge S μ < N
    · rw [leftTrunc_of_lt hA]
      exact R.beta_bound N μ x (mixedFastChartDomain_subset_base S N M _ hx) hA
    · rw [leftTrunc_of_not_lt hA]
      simpa using R.beta_nonnegative μ
  graph_summable := R.graph_summable
  input_summable := by
    simpa [mul_assoc] using R.input_summable.mul_left 2
  beta_summable := R.beta_summable
  graph_small := R.graph_small
  input_small := by
    have h1 : (∑' μ, 2 * R.inputMajorant μ * (4 * R.amplitude) ^ additiveFastDegree μ) =
        2 * ∑' μ, R.inputMajorant μ * (4 * R.amplitude) ^ additiveFastDegree μ := by
      rw [← tsum_mul_left]
      simp [mul_assoc]
    rw [h1]
    have := R.input_small
    linarith
  beta_small := R.beta_small

/-- The compatible chart library of one room. -/
def fastChartLibrary (h : S.damped = true) (R : FastChartRoom S) (hR : R.Meromorphic)
    (balancedIndices : ℕ → Finset (MixedFastIndex S))
    (balanced_complete : ∀ N μ, μ ∈ balancedIndices N ↔
      μ ≠ 0 ∧ mixedChartImbalance S μ = 0 ∧ mixedChartLeftCharge S μ < N) :
    MixedFastChartLibrary S where
  amplitude := R.amplitude
  amplitude_positive := R.amplitude_positive
  amplitude_inside := R.amplitude_inside
  stateRadius := R.stateRadius
  state_positive := R.state_positive
  state_inside := R.state_inside
  parameterRadius := R.parameterRadius
  parameter_positive := R.parameter_positive
  parameter_inside := R.parameter_inside
  chart := fastChart h R
  balancedIndices := balancedIndices
  balanced_complete := balanced_complete
  compatible N M hN hM N' M' hN' hM' hNN hMM μ x v _ _ _ := by
    have hcast : ((N' : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hNN
    refine ⟨fun hA => ?_, fun hB => ?_, fun hA hB => ?_, fun m _ _ hA => ?_⟩
    · simp [fastChart, leftTrunc, hA, lt_of_lt_of_le hA hcast]
    · exact ⟨by simp [fastChart, rightTruncState, hB, lt_of_lt_of_le hB hcast],
        by simp [fastChart, rightTrunc, hB, lt_of_lt_of_le hB hcast]⟩
    · simp [fastChart, leftTrunc, hA, lt_of_lt_of_le hA hcast]
    · simp [fastChart, leftTrunc, hA, lt_of_lt_of_le hA hcast]
  meromorphic_bounds := hR

end Hilbert16.MixedLayers
