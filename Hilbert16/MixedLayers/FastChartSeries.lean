import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# The universal chart arrays as power series

The graph, the input logarithm, the reduced field and the detuning as fast and
state power series, and the charge quotients as lower sets of fast indices.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable (S : MixedSpec)

/-- The imbalance weight of the layer derivation `Δ`. -/
def imbW : MixedFastIndex S → ℂ := fun μ => (mixedChartImbalance S μ : ℂ)

/-- The output charge quotient. -/
def leftSet (N : ℕ) : Set (MixedFastIndex S) := {μ | mixedChartLeftCharge S μ < N}

/-- The input charge quotient. -/
def rightSet (N : ℕ) : Set (MixedFastIndex S) := {μ | mixedChartRightCharge S μ < N}

/-- The output graph as a fast series. -/
def graphSer (x : MixedChartParameter S) : FastSeries (S.left.count + S.right.count) :=
  ser fun μ => fastGraph S μ x

/-- The input logarithm as a state series. -/
def inputSer (x : MixedChartParameter S) : StateSeries (S.left.count + S.right.count) :=
  PowerSeries.mk fun m => ser fun μ => fastInputCoeff S x.1 x.2.2 μ m

/-- The reduced field as a state series. -/
def fieldSer (η : ComplexSpace S.ordinaryDimension) : StateSeries (S.left.count + S.right.count) :=
  taylorSeries (fastField S η)

/-- The balanced detuning as a fast series. -/
def betaSer (x : MixedChartParameter S) : FastSeries (S.left.count + S.right.count) :=
  ser fun μ => fastBeta S μ x

/-- The input coefficients as one joint fast/state array. -/
def jointInputArray (x : MixedChartParameter S) :
    (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ :=
  fun ν => fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν)

/-- The input unit `Ψ = exp H₁` as a state series. -/
def inputUnitSer (x : MixedChartParameter S) : StateSeries (S.left.count + S.right.count) :=
  toState (scomp expCoeff (ser (jointInputArray S x)))

end Hilbert16.MixedLayers
