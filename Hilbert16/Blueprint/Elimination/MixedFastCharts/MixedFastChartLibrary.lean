import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedFastChartLibrary`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- A coherent family of the original field's one-sided chart coefficients.
Positive layer/state/ordinary radii precede all cutoffs and fiber orders.
Every smaller charge quotient retains exactly the old coefficients.
Source: `08-mixed.tex:770–927,1000–1070,1391–1423`. -/
structure MixedFastChartLibrary (S : MixedSpec) where
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_inside : 16 * amplitude < S.profileRadius
  stateRadius : ℝ
  state_positive : 0 < stateRadius
  state_inside : 16 * stateRadius < S.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 16 * parameterRadius < S.parameterRadius
  chart : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → MixedFastChart S N M amplitude stateRadius parameterRadius
  balancedIndices : ℕ → Finset (MixedFastIndex S)
  balanced_complete : ∀ N μ, μ ∈ balancedIndices N ↔
    μ ≠ 0 ∧ mixedChartImbalance S μ = 0 ∧ mixedChartLeftCharge S μ < N
  compatible : ∀ N M hN hM N' M' hN' hM', N' ≤ N → M' ≤ M →
    ∀ μ x v, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    x ∈ mixedFastChartDomain S N' M' (4 * parameterRadius) → ‖v‖ < 4 * stateRadius →
    (mixedChartLeftCharge S μ < N' →
      (chart N' M' hN' hM').graph μ x = (chart N M hN hM).graph μ x) ∧
    (mixedChartRightCharge S μ < N' →
      (chart N' M' hN' hM').inputLog μ (x, v) = (chart N M hN hM).inputLog μ (x, v) ∧
      (chart N' M' hN' hM').inputConstant μ x = (chart N M hN hM).inputConstant μ x) ∧
    (mixedChartLeftCharge S μ < N' → mixedChartRightCharge S μ < N' →
      (chart N' M' hN' hM').beta μ x = (chart N M hN hM).beta μ x) ∧
    ∀ m, 1 ≤ m → m ≤ M' → mixedChartLeftCharge S μ < N' →
      (chart N' M' hN' hM').fiber m μ x = (chart N M hN hM).fiber m μ x
  meromorphic_bounds : ∀ M hM, ∃ (K : ℝ) (p : ℕ), 0 < K ∧ ∀ N hN x δ,
    x ∈ mixedFastChartDomain S N M (4 * parameterRadius) → 0 < δ → δ ≤ 1 →
    mixedChartPoleMargin S M x δ →
    Summable (fun μ => ‖(chart N M hN hM).inputConstant μ x‖ * amplitude ^ additiveFastDegree μ) ∧
    (∑' μ, ‖(chart N M hN hM).inputConstant μ x‖ * amplitude ^ additiveFastDegree μ) ≤
      K * (1 + ‖x.1‖ + δ⁻¹) ^ p ∧
    ∀ m, 1 ≤ m → m ≤ M →
      Summable (fun μ => ‖(chart N M hN hM).fiber m μ x‖ * amplitude ^ additiveFastDegree μ) ∧
      (∑' μ, ‖(chart N M hN hM).fiber m μ x‖ * amplitude ^ additiveFastDegree μ) ≤
        K * (1 + ‖x.1‖ + δ⁻¹) ^ p
