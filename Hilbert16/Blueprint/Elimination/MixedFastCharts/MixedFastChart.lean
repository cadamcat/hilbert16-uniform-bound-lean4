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
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedFastChart`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Coefficients of the actual one-sided contractions, external-scalar
inverses and normalized output fibers. Outside their charge ideals they
are zero, so restriction is literal coefficient equality.
Source: `08-mixed.tex:770–927`. -/
structure MixedFastChart (S : MixedSpec) (N M : ℕ)
    (amplitude stateRadius parameterRadius : ℝ) where
  graph : MixedChartArray S
  inputLog : MixedChartStateArray S
  beta : MixedChartArray S
  inputConstant : MixedChartArray S
  fiber : ℕ → MixedChartArray S
  reducedFiber : ℕ → MixedChartArray S
  graph_support : ∀ μ x, ¬ mixedChartLeftCharge S μ < N → graph μ x = 0
  input_support : ∀ μ x v, ¬ mixedChartRightCharge S μ < N → inputLog μ (x, v) = 0
  beta_support : ∀ μ x, mixedChartImbalance S μ ≠ 0 ∨
    ¬ mixedChartLeftCharge S μ < N ∨ μ = 0 → beta μ x = 0
  constant_support : ∀ μ x, ¬ mixedChartRightCharge S μ < N → inputConstant μ x = 0
  fiber_support : ∀ m μ x, ¬ mixedChartLeftCharge S μ < N → fiber m μ x = 0
  graph_zero : ∀ x, graph 0 x = 0
  input_zero : ∀ x v, inputLog 0 (x, v) = 0
  input_balanced : ∀ μ x, mixedChartImbalance S μ = 0 → inputLog μ (x, 0) = 0
  scalar_independent : ∀ μ c β β' η v,
    (c, β, η) ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    (c, β', η) ∈ mixedFastChartDomain S N M (4 * parameterRadius) → ‖v‖ < 4 * stateRadius →
    graph μ (c, β, η) = graph μ (c, β', η) ∧
      inputLog μ ((c, β, η), v) = inputLog μ ((c, β', η), v) ∧
        beta μ (c, β, η) = beta μ (c, β', η)
  graph_analytic : ∀ μ, AnalyticOnNhd ℂ (graph μ)
    (mixedFastChartDomain S N M (4 * parameterRadius))
  input_analytic : ∀ μ, AnalyticOnNhd ℂ (inputLog μ)
    {y | y.1 ∈ mixedFastChartDomain S N M (4 * parameterRadius) ∧ ‖y.2‖ < 4 * stateRadius}
  beta_analytic : ∀ μ, AnalyticOnNhd ℂ (beta μ)
    (mixedFastChartDomain S N M (4 * parameterRadius))
  constant_analytic : ∀ μ, AnalyticOnNhd ℂ (inputConstant μ)
    (mixedFastChartDomain S N M (4 * parameterRadius))
  fiber_analytic : ∀ m, 1 ≤ m → m ≤ M → ∀ μ, AnalyticOnNhd ℂ (fiber m μ)
    (mixedFastChartDomain S N M (4 * parameterRadius))
  graph_equation : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N →
    ((mixedChartImbalance S μ : ℂ) + x.1) * graph μ x =
      mixedStateComposition S (mixedChartField S x.2.2) (fun ν => graph ν x) μ
  input_equation : ∀ μ x v, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    ‖v‖ < 4 * stateRadius → mixedChartRightCharge S μ < N →
    (mixedChartImbalance S μ : ℂ) * inputLog μ (x, v) -
      x.1 * v * deriv (fun z => inputLog μ (x, z)) v = beta μ x -
      deriv (mixedChartField S x.2.2 μ) v -
        mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν v)
          (fun ν => deriv (fun z => inputLog ν (x, z)) v) μ
  beta_output : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N → mixedChartImbalance S μ = 0 →
    beta μ x = mixedStateComposition S
      (fun ν v => deriv (mixedChartField S x.2.2 ν) v) (fun ν => graph ν x) μ
  constant_equation : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    mixedChartRightCharge S μ < N →
    ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1) * inputConstant μ x =
      -mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0) (mixedInputUnit inputLog x 0) μ
  linear_normalization : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N → mixedChartRightCharge S μ < N →
    mixedCoefficientProduct
      (fun ν => mixedStateComposition S (fun κ v => mixedInputUnit inputLog x v κ)
        (fun κ => graph κ x) ν) (fun ν => fiber 1 ν x) μ = if μ = 0 then 1 else 0
  linear_equation : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N →
    (mixedChartImbalance S μ : ℂ) * fiber 1 μ x =
      mixedCoefficientProduct (fun ν => mixedStateComposition S
        (fun κ v => deriv (mixedChartField S x.2.2 κ) v) (fun κ => graph κ x) ν - beta ν x)
          (fun ν => fiber 1 ν x) μ
  fiber_factorization : ∀ m μ x, 2 ≤ m → m ≤ M →
    x ∈ mixedFastChartDomain S N M (4 * parameterRadius) → mixedChartLeftCharge S μ < N →
    fiber m μ x = mixedCoefficientProduct (fun ν => fiber 1 ν x) (fun ν => reducedFiber m ν x) μ
  fiber_equation : ∀ m μ x, 2 ≤ m → m ≤ M →
    x ∈ mixedFastChartDomain S N M (4 * parameterRadius) → mixedChartLeftCharge S μ < N →
    ((mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)) * reducedFiber m μ x =
      mixedCoefficientProduct (fun ν => mixedCoefficientAnalytic (fun z => z⁻¹)
        (fun κ => fiber 1 κ x) ν)
        (fun ν => mixedFiberComposition S (mixedChartField S x.2.2) (fun κ => graph κ x)
          (fun k κ => if k < m then fiber k κ x else 0) m ν) μ
  joint_inverse : ∀ m μ x, m ≤ M →
    x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N → mixedChartRightCharge S μ < N →
    mixedFiberComposition S (fun ν v => mixedInputDetuningSubstitution S inputLog inputConstant beta x v ν)
      (fun ν => graph ν x) (fun k ν => mixedDetuningSubstitution S (fiber k) beta x ν) m μ =
        if μ = 0 ∧ m = 1 then 1 else 0
  graphMajorant : MixedFastIndex S → ℝ
  inputMajorant : MixedFastIndex S → ℝ
  betaMajorant : MixedFastIndex S → ℝ
  majorants_nonnegative : ∀ μ, 0 ≤ graphMajorant μ ∧ 0 ≤ inputMajorant μ
  graph_bound : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    ‖graph μ x‖ ≤ graphMajorant μ
  input_bound : ∀ μ x v, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    ‖v‖ < 4 * stateRadius → ‖inputLog μ (x, v)‖ ≤ inputMajorant μ
  beta_bound : ∀ μ x, x ∈ mixedFastChartDomain S N M (4 * parameterRadius) →
    ‖beta μ x‖ ≤ betaMajorant μ
  graph_summable : Summable (fun μ => graphMajorant μ * (4 * amplitude) ^ additiveFastDegree μ)
  input_summable : Summable (fun μ => inputMajorant μ * (4 * amplitude) ^ additiveFastDegree μ)
  beta_summable : Summable (fun μ => betaMajorant μ * (4 * amplitude) ^ additiveFastDegree μ)
  graph_small : (∑' μ, graphMajorant μ * (4 * amplitude) ^ additiveFastDegree μ) < stateRadius / 16
  input_small : (∑' μ, inputMajorant μ * (4 * amplitude) ^ additiveFastDegree μ) < 1 / 16
  beta_small : (∑' μ, betaMajorant μ * (4 * amplitude) ^ additiveFastDegree μ) < 1 / 4
