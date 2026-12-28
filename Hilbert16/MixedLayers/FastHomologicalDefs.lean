import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
/-! # The positive-state inverse near infinite slope -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Inverse slope, state and field parameters of the input inverse.
Source: `08-mixed.tex:836–850,1084–1092`. -/
abbrev StateHomologicalPoint (S : MixedSpec) := ℂ × ℂ × ComplexSpace S.ordinaryDimension

/-- A fixed product room for the joint inverse-slope, state and parameter germ.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateHomologicalRoom (S : MixedSpec) (rho rv : ℝ)
    (U : Set (ComplexSpace S.ordinaryDimension)) : Set (StateHomologicalPoint S) :=
  Metric.ball (0 : ℂ) rho ×ˢ Metric.ball (0 : ℂ) rv ×ˢ U

/-- The positive-state scaled inverse, with its state-constant coefficient omitted.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateHomologicalMultiplier (a : ℂ) (m : ℕ) (h : ℂ) : ℂ :=
  if m = 0 then 0 else h / (a * h - (m : ℂ))

/-- A single state term in the positive-state inverse.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateHomologicalTerm (S : MixedSpec) (a : ℂ)
    (f : ℕ → ComplexSpace S.ordinaryDimension → ℂ) (m : ℕ) (x : StateHomologicalPoint S) : ℂ :=
  stateHomologicalMultiplier a m x.1 * f m x.2.2 * x.2.1 ^ m

/-- The actual normally convergent positive-state inverse series.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateHomologicalInverse (S : MixedSpec) (a : ℂ)
    (f : ℕ → ComplexSpace S.ordinaryDimension → ℂ) (x : StateHomologicalPoint S) : ℂ :=
  ∑' m : ℕ, stateHomologicalTerm S a f m x

/-- A state term with a right side depending jointly on inverse slope and field parameters.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateJointHomologicalTerm (S : MixedSpec) (a : ℂ)
    (f : ℕ → (ℂ × ComplexSpace S.ordinaryDimension) → ℂ) (m : ℕ)
    (x : StateHomologicalPoint S) : ℂ :=
  stateHomologicalMultiplier a m x.1 * f m (x.1, x.2.2) * x.2.1 ^ m

/-- The positive-state inverse with an inverse-slope-dependent right side.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateJointHomologicalInverse (S : MixedSpec) (a : ℂ)
    (f : ℕ → (ℂ × ComplexSpace S.ordinaryDimension) → ℂ) (x : StateHomologicalPoint S) : ℂ :=
  ∑' m : ℕ, stateJointHomologicalTerm S a f m x

/-- The input coefficient step after multiplying positive-state inverses by inverse slope.
The omitted state-constant balanced row is exactly the one in the canonical input step.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def inverseSlopeInputStep (S : MixedSpec) (h : ℂ) (eta : ComplexSpace S.ordinaryDimension)
    (u : MixedFastIndex S × ℕ → ℂ) (p : MixedFastIndex S × ℕ) : ℂ := by
  classical
  exact if p.1 = 0 ∨ (p.2 = 0 ∧ mixedChartImbalance S p.1 = 0) then 0
    else if p.2 = 0 then
      fastInputRhs S eta (fun μ m => u (μ, m)) p.1 p.2 / (mixedChartImbalance S p.1 : ℂ)
    else stateHomologicalMultiplier (mixedChartImbalance S p.1 : ℂ) p.2 h *
      fastInputRhs S eta (fun μ m => u (μ, m)) p.1 p.2

/-- Finite fast-degree iterates of the regularized input step.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def inverseSlopeInputIter (S : MixedSpec) :
    ℕ → ℂ → ComplexSpace S.ordinaryDimension → MixedFastIndex S × ℕ → ℂ
  | 0 => fun _ _ _ => 0
  | k + 1 => fun h eta p =>
      inverseSlopeInputStep S h eta (inverseSlopeInputIter S k h eta) p

/-- A coefficientwise candidate for the canonical input at infinite slope.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def inverseSlopeInputCoefficient (S : MixedSpec) (h : ℂ)
    (eta : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S) (m : ℕ) : ℂ :=
  inverseSlopeInputIter S (additiveFastDegree μ + 1) h eta (μ, m)

/-- State Taylor coefficients of a right side depending on inverse slope and field parameters.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateJointTaylorCoefficient (S : MixedSpec) (F : StateHomologicalPoint S → ℂ)
    (m : ℕ) (y : ℂ × ComplexSpace S.ordinaryDimension) : ℂ :=
  iteratedDeriv m (fun v : ℂ => F (y.1, v, y.2)) 0 / (m.factorial : ℂ)

/-- The positive-state homological solution obtained from an analytic right side.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateHomologicalSolution (S : MixedSpec) (a : ℂ) (F : StateHomologicalPoint S → ℂ) :
    StateHomologicalPoint S → ℂ :=
  stateJointHomologicalInverse S a (stateJointTaylorCoefficient S F)

/-- A reduced fast-field coefficient with state and parameters kept independent.
Source: `08-mixed.tex:1–39,836–850`. -/
def inputFieldRow (S : MixedSpec) (μ : MixedFastIndex S)
    (y : ℂ × ComplexSpace S.ordinaryDimension) : ℂ := fastField S y.2 μ y.1

/-- Differentiate in the state slot while holding inverse slope and field parameters fixed.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateJointDerivative (S : MixedSpec) (F : StateHomologicalPoint S → ℂ)
    (x : StateHomologicalPoint S) : ℂ := deriv (fun v : ℂ => F (x.1, v, x.2.2)) x.2.1

/-- The actual state-function right side before applying the input homological inverse.
Each fast coefficient reads only the finite predecessor indices.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def inputJointRhs (S : MixedSpec) (u : MixedFastIndex S → StateHomologicalPoint S → ℂ)
    (μ : MixedFastIndex S) (x : StateHomologicalPoint S) : ℂ :=
  -stateJointDerivative S (fun z => fastField S z.2.2 μ z.2.1) x -
    mixedCoefficientProduct (fun ν => fastField S x.2.2 ν x.2.1)
      (fun ν => stateJointDerivative S (u ν) x) μ

/-- Joint inverse analyticity and the exact scalar inverse-slope coefficients.
Source: `08-mixed.tex:836–850,1084–1092`. -/
structure FastInputHomologicalTools (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  normal_inverse : ∀ (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension)),
    IsOpen U → 0 < rho → 0 < rv → ‖a‖ * rho ≤ 1 / 2 →
    ∀ (f : ℕ → ComplexSpace S.ordinaryDimension → ℂ) (b : ℕ → ℝ),
      Summable (fun m => b m * rv ^ m) → (∀ m, 0 ≤ b m) →
      (∀ m, AnalyticOnNhd ℂ (f m) U) → (∀ m eta, eta ∈ U → ‖f m eta‖ ≤ b m) →
      AnalyticOnNhd ℂ (stateHomologicalInverse S a f) (stateHomologicalRoom S rho rv U) ∧
        ∀ x ∈ stateHomologicalRoom S rho rv U,
          ‖stateHomologicalInverse S a f x‖ ≤ (2 * rho) * ∑' m : ℕ, b m * rv ^ m
  /-- Source: `08-mixed.tex:1084–1092`. -/
  multiplier_coefficient : ∀ (a : ℂ) (m : ℕ), 1 ≤ m → ∀ q : ℕ,
    iteratedDeriv q (stateHomologicalMultiplier a m) 0 / (q.factorial : ℂ) =
      if q = 0 then 0 else -(a ^ (q - 1)) / (m : ℂ) ^ q

  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  joint_inverse : ∀ (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension)),
    IsOpen U → 0 < rho → 0 < rv → ‖a‖ * rho ≤ 1 / 2 →
    ∀ (f : ℕ → (ℂ × ComplexSpace S.ordinaryDimension) → ℂ) (b : ℕ → ℝ),
      Summable (fun m => b m * rv ^ m) → (∀ m, 0 ≤ b m) →
      (∀ m, AnalyticOnNhd ℂ (f m) (Metric.ball (0 : ℂ) rho ×ˢ U)) →
      (∀ m y, y ∈ Metric.ball (0 : ℂ) rho ×ˢ U → ‖f m y‖ ≤ b m) →
      AnalyticOnNhd ℂ (stateJointHomologicalInverse S a f) (stateHomologicalRoom S rho rv U) ∧
        ∀ x ∈ stateHomologicalRoom S rho rv U,
          ‖stateJointHomologicalInverse S a f x‖ ≤ (2 * rho) * ∑' m : ℕ, b m * rv ^ m
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  coefficient_actual : ∀ (h : ℂ), h ≠ 0 → ∀ eta μ m,
    inverseSlopeInputCoefficient S h eta μ m = fastInputCoeff S h⁻¹ eta μ m
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  coefficient_initial : ∀ eta μ m,
    inverseSlopeInputCoefficient S 0 eta μ m =
      cf (PowerSeries.coeff m (fastFormalInputCoefficient S (fieldSer S eta) 0)) μ

  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  analytic_rhs : ∀ (a : ℂ) (rho R rv M : ℝ) (U : Set (ComplexSpace S.ordinaryDimension)),
    IsOpen U → 0 < rho → 0 < rv → rv < R → 0 ≤ M → ‖a‖ * rho ≤ 1 / 2 →
    ∀ F : StateHomologicalPoint S → ℂ,
      AnalyticOnNhd ℂ F (stateHomologicalRoom S rho R U) →
      (∀ x ∈ stateHomologicalRoom S rho R U, ‖F x‖ ≤ M) →
      AnalyticOnNhd ℂ (stateHomologicalSolution S a F) (stateHomologicalRoom S rho rv U) ∧
        ∀ x ∈ stateHomologicalRoom S rho rv U,
          ‖stateHomologicalSolution S a F x‖ ≤
            (2 * rho) * (M / (1 - rv / ((rv + R) / 2)))

  /-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`. -/
  rhs_coefficients : ∀ (a : ℂ) (rho R rv M : ℝ) (U : Set (ComplexSpace S.ordinaryDimension)),
    IsOpen U → 0 < rho → 0 < rv → rv < R → 0 ≤ M → ‖a‖ * rho ≤ 1 / 2 →
    ∀ F : StateHomologicalPoint S → ℂ,
      AnalyticOnNhd ℂ F (stateHomologicalRoom S rho R U) →
      (∀ x ∈ stateHomologicalRoom S rho R U, ‖F x‖ ≤ M) →
      ∀ y ∈ Metric.ball (0 : ℂ) rho ×ˢ U, ∀ m : ℕ,
        stateJointTaylorCoefficient S (stateHomologicalSolution S a F) m y =
          stateHomologicalMultiplier a m y.1 * stateJointTaylorCoefficient S F m y

  /-- Source: `08-mixed.tex:1–39,836–850`. -/
  field_rows_joint : S.damped = true → ∀ μ : MixedFastIndex S,
    AnalyticOnNhd ℂ (inputFieldRow S μ)
      (Metric.ball (0 : ℂ) S.stateRadius ×ˢ
        Metric.ball (complexify S.parameterCenter) S.parameterRadius)
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  state_derivative : ∀ V : Set (StateHomologicalPoint S), IsOpen V →
    ∀ F : StateHomologicalPoint S → ℂ, AnalyticOnNhd ℂ F V →
      AnalyticOnNhd ℂ (stateJointDerivative S F) V
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  input_rhs_joint : ∀ V : Set (StateHomologicalPoint S), IsOpen V →
    ∀ (u : MixedFastIndex S → StateHomologicalPoint S → ℂ) (μ : MixedFastIndex S),
      (∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => fastField S x.2.2 ν x.2.1) V) →
      (∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (u ν) V) → AnalyticOnNhd ℂ (inputJointRhs S u μ) V
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  input_rhs_coefficients : ∀ (u : MixedFastIndex S → StateHomologicalPoint S → ℂ)
    (μ : MixedFastIndex S) (y : ℂ × ComplexSpace S.ordinaryDimension),
      (∀ ν, ν ≤ μ → AnalyticAt ℂ (fastField S y.2 ν) 0) →
      (∀ ν, ν ≤ μ → AnalyticAt ℂ (fun v => u ν (y.1, v, y.2)) 0) → ∀ m : ℕ,
        stateJointTaylorCoefficient S (inputJointRhs S u μ) m y =
          fastInputRhs S y.2 (fun ν j => stateJointTaylorCoefficient S (u ν) j y) μ m

end Hilbert16.MixedLayers
