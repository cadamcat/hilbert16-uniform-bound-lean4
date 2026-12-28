import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # The actual left ordinary output in the central call arguments

The original input is linear in the old independent tuple. The fixed
ordinary strip supplies the central input by one finite analytic expression.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {D calls : ℕ} (P : Fin calls → PrimitiveCall D) (slot : Fin (a + 7) ↪ Fin D)

def leftOperationArguments (k : ℕ) (T : ℝ) : Fin (segmentCount S) → TerminalExpression P :=
  subdivisionArgumentExpressions C P slot k T 0 0
    (liftCallFreeTerminal P slot (cutLogOldExpression (inputMap C)))

def leftOperationExpression (k : ℕ) (T : ℝ) (op : BoundedAnalyticOperation (segmentCount S)) :
    TerminalExpression P := .analytic _ op (leftOperationArguments C P slot k T)

def centralAfterLeftArguments (k : ℕ) (T : ℝ) (op : BoundedAnalyticOperation (segmentCount S)) :
    Fin (bDim S) → TerminalExpression P :=
  centralArgumentExpressions C P slot k T (leftOperationExpression C P slot k T op)

theorem leftOperationArguments_regular (k : ℕ) (T : ℝ) (z : Space D) :
    ∀ i, (leftOperationArguments C P slot k T i).RegularAt z :=
  subdivisionArgumentExpressions_regular C P slot k T 0 0 _ z
    ((liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _))

theorem leftOperationExpression_regular (k : ℕ) (T : ℝ) (op : BoundedAnalyticOperation (segmentCount S))
    (z : Space D)
    (hb : (fun i => (leftOperationArguments C P slot k T i).eval z) ∈ Metric.ball op.center op.radius) :
    (leftOperationExpression C P slot k T op).RegularAt z :=
  ⟨leftOperationArguments_regular C P slot k T z, hb⟩

theorem leftOperationArguments_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (z : Space D)
    (hz : (fun i => z (slot i)) = cutLogLift C k T x) :
    (fun i => (leftOperationArguments C P slot k T i).eval z) = segmentPoint C x 0 0 T := by
  have hv : (liftCallFreeTerminal P slot (cutLogOldExpression (inputMap C))).eval z =
      additiveBActionState C x 0 := by
    rw [liftCallFreeTerminal_eval, hz, cutLogOldExpression_eval, cutLogLift_first,
      original_action_input C hx.1]
    rfl
  simpa [leftOperationArguments, subdivisionAction, subdivisionLength] using
    subdivisionArgumentExpressions_value C P slot hT hx 0 0 _ z hz hv

theorem leftOperationExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    (op : BoundedAnalyticOperation (segmentCount S))
    (hid : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ cutDomain C k T) (z : Space D)
    (hz : (fun i => z (slot i)) = cutLogLift C k T x)
    (hb : (fun i => (leftOperationArguments C P slot k T i).eval z) ∈ Metric.ball op.center op.radius) :
    (leftOperationExpression C P slot k T op).eval z = additiveBActionState C x T := by
  have ha := leftOperationArguments_value C P slot hT hx z hz
  change op.value (fun i => (leftOperationArguments C P slot k T i).eval z) = _
  rw [ha]
  have hlen : 0 + T ≤ additiveBActionLength C x := by linarith only [hx.2.1, hx.2.2, hT]
  simpa only [zero_add] using hid x hx.1 0 le_rfl hlen (ha ▸ hb)

theorem centralAfterLeftArguments_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    (op : BoundedAnalyticOperation (segmentCount S))
    (hid : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ cutDomain C k T) (z : Space D)
    (hz : (fun i => z (slot i)) = cutLogLift C k T x)
    (hb : (fun i => (leftOperationArguments C P slot k T i).eval z) ∈ Metric.ball op.center op.radius) :
    (fun i => (centralAfterLeftArguments C P slot k T op i).eval z) =
      reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T) :=
  centralArgumentExpressions_value C P slot hT hx _ z hz
    (leftOperationExpression_value C P slot hT op hid hx z hz hb)

end Hilbert16.RawPackets.AdditiveBActionNormalization
