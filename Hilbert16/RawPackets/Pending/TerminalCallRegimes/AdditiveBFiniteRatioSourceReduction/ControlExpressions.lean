import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Actual old-input expressions for the finite additive controls

Both independent clocks enter the exact quotient and its derivatives.
Only the original positive inner clock is inverted.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def controlArguments (x : Space a) (T : ℝ) : Space 3 :=
  ![(C.layout x).2.2.1, additiveBActionLength C x / (C.layout x).1, T / (C.layout x).1]

def controlExpressions (T : ℝ) : Fin 3 → CallFreeTerminalExpression a :=
  ![terminalLinearExpression (deltaMap C),
    .mul (terminalLinearExpression (outerMap C - innerMap C)) (.inv (terminalLinearExpression (innerMap C))),
    .mul (.constant T) (.inv (terminalLinearExpression (innerMap C)))]

theorem controlExpressions_eval (T : ℝ) (x : Space a) :
    (fun j => (controlExpressions C T j).eval x) = controlArguments C x T := by
  ext j
  fin_cases j <;> simp [controlExpressions, controlArguments, TerminalExpression.eval,
    terminalLinearExpression_eval, deltaMap, outerMap, innerMap, firstMap, restMap,
    div_eq_mul_inv, additiveBActionLength]

theorem controlExpressions_regular (T : ℝ) (x : Space a) (hq : (C.layout x).1 ≠ 0) :
    ∀ j, (controlExpressions C T j).RegularAt x := by
  intro j
  have hi : (terminalLinearExpression (innerMap C)).eval x ≠ 0 := by
    rw [terminalLinearExpression_eval]
    exact hq
  fin_cases j
  · exact terminalLinearExpression_regular _ _
  · exact ⟨terminalLinearExpression_regular _ _, terminalLinearExpression_regular _ _, hi⟩
  · exact ⟨trivial, terminalLinearExpression_regular _ _, hi⟩

theorem controlArguments_tendsto (x : ℕ → Space a)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    {δ M : ℝ} (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ))
    (hM : Tendsto (fun n => additiveBActionLength C (x n) / (C.layout (x n)).1) atTop (𝓝 M))
    (T : ℝ) : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact hδ
  · exact hM
  · exact fixed_cut_div_inner_tendsto C x hq T

end Hilbert16.RawPackets.AdditiveBActionNormalization
