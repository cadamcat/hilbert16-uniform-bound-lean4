import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRecipe
/-! # Fixed inverse-slope coefficients before endpoint charge grouping -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Ordinary state and field parameters of an endpoint coefficient.
Source: `08-mixed.tex:1094–1118,1130–1135`. -/
abbrev FastEndpointOrdinaryPoint (S : MixedSpec) := ℂ × ComplexSpace S.ordinaryDimension

/-- The ordinary coefficient box, independent of endpoint fast amplitudes.
Source: `08-mixed.tex:1094–1118,1130–1135`. -/
def fastEndpointOrdinaryRoom (S : MixedSpec) (rv reta : ℝ) : Set (FastEndpointOrdinaryPoint S) :=
  {y | ‖y.1 - (S.stateCenter : ℂ)‖ < rv ∧ ‖y.2 - complexify S.parameterCenter‖ < reta}

/-- The actual endpoint factor's fixed inverse-slope coefficient, after the prescribed removable value.
Source: `08-mixed.tex:1009–1022,1073–1137`. -/
def fastEndpointInfinityCoefficient (S : MixedSpec) (degree ell q : ℕ)
    (μ : MixedFastIndex S × MixedFastIndex S) (y : FastEndpointOrdinaryPoint S) : ℂ :=
  iteratedDeriv q (fastInfinityExtension
    (fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1)) 0 / (q.factorial : ℂ)

/-- Exactly the summand in the original regrouped terminal coefficient.
Source: `08-mixed.tex:1009–1022,1073–1137`. -/
def fastEndpointWeightedTerm (S : MixedSpec) (degree : ℕ) (tau : ℚ) (ell q : ℕ)
    (μ : MixedFastIndex S × MixedFastIndex S) (x : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = tau then
    fastMonomial (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i) *
      iteratedDeriv q (fastInfinityExtension
        (fastEndpointFactor S degree ell μ.1 μ.2 x.2.2.2 x.2.2.1)) 0 / (q.factorial : ℂ)
    else 0

/-- The fixed coefficient's analytic data on radii chosen before the inverse-slope degree.
Source: `08-mixed.tex:1094–1118,1130–1135,1377–1400`. -/
structure FastEndpointCoefficientData (S : MixedSpec) (degree ell q : ℕ) (rE rv reta : ℝ) where
  /-- Source: `08-mixed.tex:1094–1118`. -/
  amplitude_positive : 0 < rE
  /-- Source: `08-mixed.tex:1094–1118`. -/
  state_positive : 0 < rv
  /-- Source: `08-mixed.tex:1094–1118`. -/
  parameter_positive : 0 < reta
  /-- Source: `08-mixed.tex:1094–1118,1130–1135`. -/
  majorant : (MixedFastIndex S × MixedFastIndex S) → ℝ
  /-- Source: `08-mixed.tex:1094–1118,1130–1135`. -/
  nonnegative : ∀ μ, 0 ≤ majorant μ
  /-- Source: `08-mixed.tex:1094–1118,1130–1135`. -/
  summable : Summable (fun μ => majorant μ * rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2))
  /-- Source: `08-mixed.tex:1094–1118,1130–1135`. -/
  analytic : ∀ μ, AnalyticOnNhd ℂ (fastEndpointInfinityCoefficient S degree ell q μ)
    (fastEndpointOrdinaryRoom S rv reta)
  /-- Source: `08-mixed.tex:1094–1118,1130–1135`. -/
  bounded : ∀ μ y, y ∈ fastEndpointOrdinaryRoom S rv reta →
    ‖fastEndpointInfinityCoefficient S degree ell q μ y‖ ≤ majorant μ

end Hilbert16.MixedLayers
