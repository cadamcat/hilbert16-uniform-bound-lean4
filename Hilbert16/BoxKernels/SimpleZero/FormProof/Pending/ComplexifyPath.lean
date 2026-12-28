import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.TerminalModels.RealFactorCharts
/-!
# Chain rule along complexified real paths
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

/-
Proof sketch:
`fun t => complexify (w t)` is `Hilbert16.TerminalModels.complexifyLinear n ∘ w`
(`complexifyLinear_apply`), so it has derivative `complexify w'`
(`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`). Compose with
`(hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt`.
-/
/-- Chain rule for a complex-differentiable function along a complexified real path. -/
theorem hasDerivAt_comp_complexify {n : ℕ} {F : ComplexSpace n → ℂ} {w : ℝ → Space n}
    {w' : Space n} {s : ℝ} (hF : DifferentiableAt ℂ F (complexify (w s)))
    (hw : HasDerivAt w w' s) :
    HasDerivAt (fun t => F (complexify (w t))) (fderiv ℂ F (complexify (w s)) (complexify w')) s := by
  have hwc : HasDerivAt (fun t : ℝ => complexify (w t)) (complexify w') s := by
    convert (Hilbert16.TerminalModels.complexifyLinear n).hasFDerivAt.comp_hasDerivAt s hw using 1
    all_goals
      funext x
      simp only [Function.comp_apply, Hilbert16.TerminalModels.complexifyLinear_apply]
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
    (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hwc

end Hilbert16.BoxKernels
