import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.Pending.FastFieldJointAnalytic
import Hilbert16.MixedLayers.Pending.InputJointRhsAnalytic
import Hilbert16.MixedLayers.Pending.InputJointRhsCoefficient
import Hilbert16.MixedLayers.Pending.StateJointDerivativeAnalytic
/-! # Joint analytic functions behind the input coefficient equations -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Finite fast-index right sides are analytic in the independent variables.
Source: `08-mixed.tex:1–39,836–850,1084–1092`. -/
theorem inputJointRhs_analytic_of_rows (S : MixedSpec)
    (V : Set (StateHomologicalPoint S)) (hV : IsOpen V)
    (u : MixedFastIndex S → StateHomologicalPoint S → ℂ) (μ : MixedFastIndex S)
    (hField : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => fastField S x.2.2 ν x.2.1) V)
    (hInput : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (u ν) V) :
    AnalyticOnNhd ℂ (inputJointRhs S u μ) V :=
  inputJointRhs_analytic S (stateJointDerivative_analytic S) V hV u μ hField hInput

end Hilbert16.MixedLayers
