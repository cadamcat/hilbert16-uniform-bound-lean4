import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Exact original arguments of the central additive source call

The finite array retains the full reanchored independent tuple. Its
incoming state can be a separate coordinate in any larger ambient.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem centralDeltaExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) :
    (subdivisionDeltaExpression C 1).eval (cutLogLift C k T x) =
      (C.layout x).2.2.1 * (C.layout x).1 / additiveBActionPoint C x T := by
  simp only [subdivisionDeltaExpression, TerminalExpression.eval, cutLogOldExpression_eval,
    cutLogLift_first, cutLogReciprocalExpression_value C hT hx]
  change (C.layout x).2.2.1 * (C.layout x).1 * (additiveBActionPoint C x T)⁻¹ = _
  rw [div_eq_mul_inv]

/-- Evaluation gives the literal old reanchored tuple, on the full
original open base and with every original amplitude independent. -/
theorem centralArgumentExpressions_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 7) ↪ Fin D) {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (v : TerminalExpression P)
    (z : Space D) (hz : (fun i => z (slot i)) = cutLogLift C k T x)
    (hv : v.eval z = additiveBActionState C x T) :
    (fun i => (centralArgumentExpressions C P slot k T v i).eval z) =
      reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T) := by
  have hl (e : CallFreeTerminalExpression (a + 7)) :
      (liftCallFreeTerminal P slot e).eval z = e.eval (cutLogLift C k T x) := by
    rw [liftCallFreeTerminal_eval, hz]
  simp only [centralArgumentExpressions, expression_append_eval, hl,
    cutLogClockExpression_value C hT hx, centralDeltaExpression_value C hT hx,
    centralSlowExpression_value C hT hx, subdivisionLeftExpression_value C hT hx,
    centralRightExpression_value C hT hx, cutLogOldCoordinate_eval,
    cutLogLift_first, TerminalExpression.eval, hv]
  rw [central_outer_clock]
  simp only [reanchoredPoint, reanchoredLayout]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
