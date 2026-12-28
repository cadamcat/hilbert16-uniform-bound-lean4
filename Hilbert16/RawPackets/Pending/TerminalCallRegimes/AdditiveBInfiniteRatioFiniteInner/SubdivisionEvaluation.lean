import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Literal original segment arguments on the logarithmic graph

The finite argument arrays recover the old independent segments exactly,
including the incoming state and both normalized local controls.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem subdivisionParameterExpressions_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (reference : ℝ) (j : Fin 4) :
    (fun i => (subdivisionParameterExpressions C k T j i).eval (cutLogLift C k T x)) =
      (segmentLayout C x reference (subdivisionAction k T (additiveBActionLength C x) j.castSucc)
        (subdivisionLength k T (additiveBActionLength C x) j)).2.2.2.2 := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [subdivisionParameterExpressions, Fin.append_left]
      rw [subdivisionSlowExpression_value C hT hx]
      simp only [segmentLayout, normalCenter, Fin.append_left, subdivision_end]
    · simp only [subdivisionParameterExpressions, Fin.append_left, Fin.append_right,
        cutLogOldCoordinate_eval, cutLogLift_first, segmentLayout, normalCenter]
      rfl
  · simp only [subdivisionParameterExpressions, segmentLayout, normalCenter, Fin.append_right]
    fin_cases i
    · change (subdivisionDeltaExpression C j.castSucc).eval (cutLogLift C k T x) = _
      exact subdivisionDeltaExpression_value C hT hx j.castSucc
    · change (subdivisionRatioExpression C k T j).eval (cutLogLift C k T x) = _
      exact subdivisionRatioExpression_value C hT hx j

/-- Every component agrees before differentiating the old independent
arguments; the state expression is substituted only at evaluation. -/
theorem subdivisionArgumentExpressions_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 7) ↪ Fin D) {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (reference : ℝ) (j : Fin 4)
    (v : TerminalExpression P) (z : Space D) (hz : (fun i => z (slot i)) = cutLogLift C k T x)
    (hv : v.eval z =
      additiveBActionState C x (subdivisionAction k T (additiveBActionLength C x) j.castSucc)) :
    (fun i => (subdivisionArgumentExpressions C P slot k T reference j v i).eval z) =
      segmentPoint C x reference (subdivisionAction k T (additiveBActionLength C x) j.castSucc)
        (subdivisionLength k T (additiveBActionLength C x) j) := by
  have hl (e : CallFreeTerminalExpression (a + 7)) :
      (liftCallFreeTerminal P slot e).eval z = e.eval (cutLogLift C k T x) := by
    rw [liftCallFreeTerminal_eval, hz]
  simp only [subdivisionArgumentExpressions, expression_append_eval, hl, subdivisionLengthExpression_value,
    subdivisionLeftExpression_value C hT hx, subdivisionRightExpression_value C hT hx,
    subdivisionParameterExpressions_value C hT hx reference, TerminalExpression.eval, hv]
  simp only [segmentPoint, segmentLayout, subdivision_end, sub_eq_add_neg]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
