import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Universal coefficient arrays of the fast-damping charts

The output graph, the input logarithm, the balanced detuning, the input
constant and the output fibers are defined once, for every charge, by their
triangular coefficient equations. The divisors are inverted literally; on the
pole-free domain of a cutoff they are nonzero for every charge below that
cutoff, and a chart is the restriction of these universal arrays to its charge
quotient. Restriction to a smaller quotient is therefore literal equality.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Values of a triangular recursion: `step f i` only reads values of `f` at
indices of smaller rank, so iterating `rank i + 1` times from any start
already gives the stable value at `i`. -/
def triangularFix {I α : Type*} (rank : I → ℕ) (step : (I → α) → I → α) (init : I → α) :
    I → α :=
  fun i => (step^[rank i + 1] init) i

variable (S : MixedSpec)

/-- Fast part of a joint fast/state index. -/
def jointFront (ν : Fin (S.left.count + S.right.count + 1) → ℕ) : MixedFastIndex S :=
  fun i => ν (Fin.castAdd 1 i)

/-- State part of a joint fast/state index. -/
def jointLast (ν : Fin (S.left.count + S.right.count + 1) → ℕ) : ℕ :=
  ν (Fin.last (S.left.count + S.right.count))

/-- The joint index of a fast index and a state degree. -/
def jointIndex (μ : MixedFastIndex S) (m : ℕ) : Fin (S.left.count + S.right.count + 1) → ℕ :=
  Fin.append μ (fun _ : Fin 1 => m)

/-- The field coefficients with the fast-constant row removed. On the field's
room this row vanishes identically, because the field vanishes on the slow
locus. -/
def fastField (η : ComplexSpace S.ordinaryDimension) : MixedFastIndex S → ℂ → ℂ :=
  fun κ => if κ = 0 then fun _ => 0 else mixedChartField S η κ

/-- State Taylor coefficients of the reduced field. -/
def fastTaylor (η : ComplexSpace S.ordinaryDimension) (κ : MixedFastIndex S) (j : ℕ) : ℂ :=
  iteratedDeriv j (fastField S η κ) 0 / (j.factorial : ℂ)

/-- One step of the output graph equation `(Δ + c) φ = g(X, Y, φ)`. -/
def fastGraphStep (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) : ℂ :=
  if μ = 0 then 0
  else mixedStateComposition S (fastField S η) φ μ / ((mixedChartImbalance S μ : ℂ) + c)

/-- Coefficients of the output graph. -/
def fastGraphCoeff (c : ℂ) (η : ComplexSpace S.ordinaryDimension) : MixedFastIndex S → ℂ :=
  triangularFix additiveFastDegree (fastGraphStep S c η) 0

/-- The output graph, independent of the external scalar. -/
def fastGraph : MixedChartArray S := fun μ x => fastGraphCoeff S x.1 x.2.2 μ

/-- State-degree `m` coefficient of `-g_v - g ∂_v H` at the fast index `μ`. -/
def fastInputRhs (η : ComplexSpace S.ordinaryDimension) (h : MixedFastIndex S → ℕ → ℂ)
    (μ : MixedFastIndex S) (m : ℕ) : ℂ :=
  -(((m : ℂ) + 1) * fastTaylor S η μ (m + 1)) -
    mixedCoefficientProduct (fun ν => fastTaylor S η (jointFront S ν) (jointLast S ν))
      (fun ν => ((jointLast S ν : ℂ) + 1) * h (jointFront S ν) (jointLast S ν + 1))
      (jointIndex S μ m)

/-- One step of the input equation `(Δ - c v ∂_v) H = β - g_v - g ∂_v H`, with
zero balanced state-constant coefficients. -/
def fastInputStep (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (h : MixedFastIndex S × ℕ → ℂ) (p : MixedFastIndex S × ℕ) : ℂ :=
  if p.1 = 0 ∨ (p.2 = 0 ∧ mixedChartImbalance S p.1 = 0) then 0
  else fastInputRhs S η (fun μ m => h (μ, m)) p.1 p.2 /
    ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * c)

/-- State power-series coefficients of the input logarithm. -/
def fastInputCoeff (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (μ : MixedFastIndex S) (m : ℕ) : ℂ :=
  triangularFix (fun p : MixedFastIndex S × ℕ => additiveFastDegree p.1)
    (fastInputStep S c η) 0 (μ, m)

/-- The input logarithm as a function of the state. -/
def fastInputLog : MixedChartStateArray S :=
  fun μ y => ∑' m : ℕ, fastInputCoeff S y.1.1 y.1.2.2 μ m * y.2 ^ m

/-- The balanced detuning, read off from the omitted balanced state-constant
coefficient of the input equation. -/
def fastBeta : MixedChartArray S := fun μ x =>
  if μ ≠ 0 ∧ mixedChartImbalance S μ = 0 then
    -fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0
  else 0

/-- The input constant, solving `(Δ + c - β_s) f = -g(X, Y, 0) Ψ(X, Y, 0)`. -/
def fastConstant : MixedChartArray S := fun μ x =>
  -mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
      (mixedInputUnit (fastInputLog S) x 0) μ /
    ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1)

/-- The state derivative of the field along the output graph, `b = g_v(X, Y, φ)`. -/
def fastDerivComposition (x : MixedChartParameter S) : MixedFastIndex S → ℂ := fun μ =>
  mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
    (fun ν => fastGraph S ν x) μ

/-- `Δ⁻¹ (b - β)`, zero on balance. -/
def fastLinearLog (x : MixedChartParameter S) : MixedFastIndex S → ℂ := fun μ =>
  if mixedChartImbalance S μ = 0 then 0
  else (fastDerivComposition S x μ - fastBeta S μ x) / (mixedChartImbalance S μ : ℂ)

/-- The unnormalized linear fiber `t₁⁰ = exp (Δ⁻¹ (b - β))`. -/
def fastLinearSeed (x : MixedChartParameter S) : MixedFastIndex S → ℂ :=
  mixedCoefficientAnalytic Complex.exp (fastLinearLog S x)

/-- The input unit along the output graph, `Ψ(X, Y, φ)`. -/
def fastInputGraph (x : MixedChartParameter S) : MixedFastIndex S → ℂ :=
  mixedStateComposition S (fun κ v => mixedInputUnit (fastInputLog S) x v κ)
    (fun κ => fastGraph S κ x)

/-- `Ψ(φ) t₁⁰`, balanced in the joint ring. -/
def fastLinearDefect (x : MixedChartParameter S) : MixedFastIndex S → ℂ :=
  fun μ => mixedCoefficientProduct (fastInputGraph S x) (fastLinearSeed S x) μ

/-- The balanced part of the reciprocal of `Ψ(φ) t₁⁰`. -/
def fastBalancedReciprocal (x : MixedChartParameter S) : MixedFastIndex S → ℂ := fun μ =>
  if mixedChartImbalance S μ = 0 then
    mixedCoefficientAnalytic (fun z => z⁻¹) (fastLinearDefect S x) μ
  else 0

/-- The normalized linear output fiber `t₁`. -/
def fastFiberOne : MixedChartArray S := fun μ x =>
  mixedCoefficientProduct (fastLinearSeed S x) (fastBalancedReciprocal S x) μ

/-- The reduced fiber `s_m` from the fibers of lower order. -/
def fastReducedStep (m : ℕ) (prev : ℕ → MixedChartArray S) : MixedChartArray S := fun μ x =>
  mixedCoefficientProduct
      (fun ν => mixedCoefficientAnalytic (fun z => z⁻¹) (fun κ => fastFiberOne S κ x) ν)
      (fun ν => mixedFiberComposition S (mixedChartField S x.2.2) (fun κ => fastGraph S κ x)
        (fun k κ => if k < m then prev k κ x else 0) m ν) μ /
    ((mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1))

/-- All fibers up to a given order. -/
def fastFiberStage : ℕ → ℕ → MixedChartArray S
  | 0 => fun _ => 0
  | m + 1 => Function.update (fastFiberStage m) (m + 1)
      (if m = 0 then fastFiberOne S else fun μ x =>
        mixedCoefficientProduct (fun ν => fastFiberOne S ν x)
          (fun ν => fastReducedStep S (m + 1) (fastFiberStage m) ν x) μ)

/-- The output fiber of order `m` (zero for `m = 0`). -/
def fastFiber (m : ℕ) : MixedChartArray S := fastFiberStage S m m

/-- The reduced output fiber `s_m = t_m / t₁` of order `m ≥ 2`. -/
def fastReducedFiber (m : ℕ) : MixedChartArray S := fastReducedStep S m (fastFiberStage S (m - 1))

/-- Restriction to the output charge quotient. -/
def leftTrunc (N : ℕ) (F : MixedChartArray S) : MixedChartArray S := fun μ x =>
  if mixedChartLeftCharge S μ < N then F μ x else 0

/-- Restriction to the input charge quotient. -/
def rightTrunc (N : ℕ) (F : MixedChartArray S) : MixedChartArray S := fun μ x =>
  if mixedChartRightCharge S μ < N then F μ x else 0

/-- The input logarithm restricted to the input charge quotient. -/
def rightTruncState (N : ℕ) (H : MixedChartStateArray S) : MixedChartStateArray S := fun μ y =>
  if mixedChartRightCharge S μ < N then H μ y else 0

/-- The open room of a cutoff, without the pole conditions. -/
def fastBaseDomain (N : ℕ) (radius : ℝ) : Set (MixedChartParameter S) :=
  {x | 64 * ((N : ℝ) + 1) < ‖x.1‖ ∧ -‖x.1‖ / 2 < x.1.re ∧ ‖x.2.1‖ < 1 ∧
    ‖x.2.2 - complexify S.parameterCenter‖ < radius}

theorem mixedFastChartDomain_subset_base (N M : ℕ) (radius : ℝ) :
    mixedFastChartDomain S N M radius ⊆ fastBaseDomain S N radius :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

/-- One common room with uniform coefficient majorants for the graph, the
input logarithm and the detuning. -/
structure FastChartRoom where
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_inside : 16 * amplitude < S.profileRadius
  stateRadius : ℝ
  state_positive : 0 < stateRadius
  state_inside : 16 * stateRadius < S.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 16 * parameterRadius < S.parameterRadius
  graphMajorant : MixedFastIndex S → ℝ
  inputMajorant : MixedFastIndex S → ℝ
  betaMajorant : MixedFastIndex S → ℝ
  majorants_nonnegative : ∀ μ, 0 ≤ graphMajorant μ ∧ 0 ≤ inputMajorant μ
  beta_nonnegative : ∀ μ, 0 ≤ betaMajorant μ
  graph_bound : ∀ N μ x, x ∈ fastBaseDomain S N (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N → ‖fastGraph S μ x‖ ≤ graphMajorant μ
  input_coeff_bound : ∀ N μ x m, x ∈ fastBaseDomain S N (4 * parameterRadius) →
    mixedChartRightCharge S μ < N →
    ‖fastInputCoeff S x.1 x.2.2 μ m‖ * (8 * stateRadius) ^ m ≤ inputMajorant μ
  beta_bound : ∀ N μ x, x ∈ fastBaseDomain S N (4 * parameterRadius) →
    mixedChartLeftCharge S μ < N → ‖fastBeta S μ x‖ ≤ betaMajorant μ
  graph_summable : Summable (fun μ => graphMajorant μ * (4 * amplitude) ^ additiveFastDegree μ)
  input_summable : Summable (fun μ => inputMajorant μ * (4 * amplitude) ^ additiveFastDegree μ)
  beta_summable : Summable (fun μ => betaMajorant μ * (4 * amplitude) ^ additiveFastDegree μ)
  graph_small : (∑' μ, graphMajorant μ * (4 * amplitude) ^ additiveFastDegree μ) < stateRadius / 16
  input_small : (∑' μ, inputMajorant μ * (4 * amplitude) ^ additiveFastDegree μ) < 1 / 32
  beta_small : (∑' μ, betaMajorant μ * (4 * amplitude) ^ additiveFastDegree μ) < 1 / 4

/-- Polynomial pole bounds for the input constant and the output fibers of a
room, uniformly in the cutoff. -/
def FastChartRoom.Meromorphic (R : FastChartRoom S) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ (K : ℝ) (p : ℕ), 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ x δ,
    x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius) → 0 < δ → δ ≤ 1 →
    mixedChartPoleMargin S M x δ →
    Summable (fun μ =>
      ‖rightTrunc S N (fastConstant S) μ x‖ * R.amplitude ^ additiveFastDegree μ) ∧
    (∑' μ, ‖rightTrunc S N (fastConstant S) μ x‖ * R.amplitude ^ additiveFastDegree μ) ≤
      K * (1 + ‖x.1‖ + δ⁻¹) ^ p ∧
    ∀ m, 1 ≤ m → m ≤ M →
      Summable (fun μ =>
        ‖leftTrunc S N (fastFiber S m) μ x‖ * R.amplitude ^ additiveFastDegree μ) ∧
      (∑' μ, ‖leftTrunc S N (fastFiber S m) μ x‖ * R.amplitude ^ additiveFastDegree μ) ≤
        K * (1 + ‖x.1‖ + δ⁻¹) ^ p

end Hilbert16.MixedLayers
