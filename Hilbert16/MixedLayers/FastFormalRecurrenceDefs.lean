import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastSeries
/-! # Finite inverse-slope coefficient recurrences of the graph and input -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The coefficient of a state substitution at a fixed inverse-slope degree.
The substituted series has zero inverse-slope constant term in its application.
Source: `08-mixed.tex:1084–1109`. -/
def fastFormalGraphComposition (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count))
    (u : ℕ → FastSeries (S.left.count + S.right.count)) (q : ℕ) :
    FastSeries (S.left.count + S.right.count) :=
  ∑ m ∈ Finset.range (q + 1), PowerSeries.coeff m g *
    PowerSeries.coeff q ((PowerSeries.mk u) ^ m)

/-- Advancing the graph equation by one inverse-slope degree.
Source: `08-mixed.tex:1084–1109`. -/
def fastFormalGraphStep (S : MixedSpec) (g : StateSeries (S.left.count + S.right.count))
    (u : ℕ → FastSeries (S.left.count + S.right.count)) :
    ℕ → FastSeries (S.left.count + S.right.count)
  | 0 => 0
  | q + 1 => fastFormalGraphComposition S g u q - wderiv (imbW S) (u q)

/-- The graph coefficients obtained by the triangular inverse-slope recursion.
Source: `08-mixed.tex:1084–1109`. -/
def fastFormalGraphCoefficient (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count)) :
    ℕ → FastSeries (S.left.count + S.right.count) :=
  triangularFix (fun q : ℕ => q) (fastFormalGraphStep S g) 0

/-- The positive-state part of the next input coefficient.
Source: `08-mixed.tex:1084–1092`. -/
def fastFormalInputPositive (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count)) (q : ℕ)
    (H : StateSeries (S.left.count + S.right.count)) : StateSeries (S.left.count + S.right.count) :=
  stateCompensatedPrimitive
    (vwderiv (imbW S) H + g * PowerSeries.derivative H +
      if q = 0 then PowerSeries.derivative g else 0)

/-- Input coefficients with the state-constant off-balance correction applied after
computing the positive state degrees.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def fastFormalInputCoefficient (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count)) :
    ℕ → StateSeries (S.left.count + S.right.count)
  | 0 => -PowerSeries.C (fastOffPrimitive S (PowerSeries.coeff 1 g))
  | q + 1 =>
    let U := fastFormalInputPositive S g q (fastFormalInputCoefficient S g q)
    U - PowerSeries.C (fastOffPrimitive S (PowerSeries.coeff 0 (g * PowerSeries.derivative U)))

/-- The balanced detuning coefficient paired with each input coefficient.
Source: `08-mixed.tex:836–870,1084–1092`. -/
def fastFormalInputBeta (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count)) :
    ℕ → FastSeries (S.left.count + S.right.count)
  | 0 => fastBalancedPart S (PowerSeries.coeff 1 g)
  | q + 1 =>
    let U := fastFormalInputPositive S g q (fastFormalInputCoefficient S g q)
    fastBalancedPart S (PowerSeries.coeff 0 (g * PowerSeries.derivative U))

/-- The order-q right side of the multiplied input equation before removing its
state-constant balanced coefficient.
Source: `08-mixed.tex:1084–1092`. -/
def fastFormalInputSource (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count)) (q : ℕ) :
    StateSeries (S.left.count + S.right.count) :=
  vwderiv (imbW S) (fastFormalInputCoefficient S g q) +
    g * PowerSeries.derivative (fastFormalInputCoefficient S g q) +
    if q = 0 then PowerSeries.derivative g else 0

/-- The graph and input coefficient equations with their balanced normalization.
Source: `08-mixed.tex:836–870,1084–1110`. -/
structure FastFormalRecurrenceIdentities (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:1084–1109`. -/
  graph_fixed : ∀ (g : StateSeries (S.left.count + S.right.count)) (q : ℕ),
    fastFormalGraphCoefficient S g q =
      fastFormalGraphStep S g (fastFormalGraphCoefficient S g) q
  /-- Source: `08-mixed.tex:1084–1092`. -/
  input_constant : ∀ (g : StateSeries (S.left.count + S.right.count)) (q : ℕ),
    PowerSeries.coeff 0 (fastFormalInputSource S g q) = fastFormalInputBeta S g q
  /-- Source: `08-mixed.tex:1084–1092`. -/
  input_successor : ∀ (g : StateSeries (S.left.count + S.right.count)) (q : ℕ),
    PowerSeries.X * PowerSeries.derivative (fastFormalInputCoefficient S g (q + 1)) =
      fastFormalInputSource S g q - PowerSeries.C (fastFormalInputBeta S g q)
  /-- Source: `08-mixed.tex:836–850,1084–1092`. -/
  input_initial : ∀ g : StateSeries (S.left.count + S.right.count),
    PowerSeries.X * PowerSeries.derivative (fastFormalInputCoefficient S g 0) = 0
  /-- Source: `08-mixed.tex:836–870`. -/
  input_balanced_zero : ∀ (g : StateSeries (S.left.count + S.right.count)) (q : ℕ),
    fastBalancedPart S (PowerSeries.coeff 0 (fastFormalInputCoefficient S g q)) = 0
  /-- Source: `08-mixed.tex:836–870`. -/
  beta_balanced : ∀ (g : StateSeries (S.left.count + S.right.count)) (q : ℕ),
    fastBalancedPart S (fastFormalInputBeta S g q) = fastFormalInputBeta S g q

end Hilbert16.MixedLayers
