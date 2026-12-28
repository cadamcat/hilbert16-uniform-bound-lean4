import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.Pending.ProductAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

/-- Source: `08-mixed.tex:1–39,836–850,1084–1092`.

Apply the supplied state-derivative analyticity to the field row μ and to u_ν for ν<=μ. The already proved analyticOnNhd_mixedCoefficientProduct accepts precisely those finite-predecessor hypotheses. Combine its analytic product coefficient with the negative field derivative by subtraction and unfold inputJointRhs. No assumption about all infinitely many rows on a common h disk is introduced.
Constants: ONLY ν<=μ have to be analytic on the common room; derivative callback explicit. -/
theorem inputJointRhs_analytic (S : MixedSpec)
    (hDerivative : ∀ V : Set (StateHomologicalPoint S), IsOpen V →
      ∀ F : StateHomologicalPoint S → ℂ, AnalyticOnNhd ℂ F V →
        AnalyticOnNhd ℂ (stateJointDerivative S F) V)
    (V : Set (StateHomologicalPoint S)) (hV : IsOpen V)
    (u : MixedFastIndex S → StateHomologicalPoint S → ℂ) (μ : MixedFastIndex S)
    (hField : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => fastField S x.2.2 ν x.2.1) V)
    (hInput : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (u ν) V) :
    AnalyticOnNhd ℂ (inputJointRhs S u μ) V := by
  have hFieldDerivative :
      AnalyticOnNhd ℂ
        (fun x => stateJointDerivative S
          (fun z => fastField S z.2.2 μ z.2.1) x) V :=
    hDerivative V hV _ (hField μ le_rfl)
  have hInputDerivative : ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (fun x => stateJointDerivative S (u ν) x) V := by
    intro ν hν
    exact hDerivative V hV (u ν) (hInput ν hν)
  have hProduct :
      AnalyticOnNhd ℂ
        (fun x => mixedCoefficientProduct
          (fun ν => fastField S x.2.2 ν x.2.1)
          (fun ν => stateJointDerivative S (u ν) x) μ) V :=
    analyticOnNhd_mixedCoefficientProduct
      (fun ν hν => hField ν hν) hInputDerivative
  change AnalyticOnNhd ℂ
    (fun x => -stateJointDerivative S
      (fun z => fastField S z.2.2 μ z.2.1) x -
      mixedCoefficientProduct
        (fun ν => fastField S x.2.2 ν x.2.1)
        (fun ν => stateJointDerivative S (u ν) x) μ) V
  exact hFieldDerivative.neg.sub hProduct

end Hilbert16.MixedLayers
