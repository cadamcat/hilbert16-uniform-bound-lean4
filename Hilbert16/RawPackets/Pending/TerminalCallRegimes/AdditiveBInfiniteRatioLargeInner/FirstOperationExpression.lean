import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # The first ordinary output as a finite expression

The actual old input state supplies the first strip. Its finite arguments
are evaluated only inside the admitted ball of the chosen operation.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerFirstExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T : ℝ) : Fin (segmentCount S) → TerminalExpression P :=
  largeInnerSegmentArguments C P slot c T 0 0
    (liftCallFreeTerminal P slot (largeInnerClockOldExpression (inputMap C)))

def largeInnerFirstOperation {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T : ℝ) (A : BoundedAnalyticOperation (segmentCount S)) :
    TerminalExpression P := .analytic _ A (largeInnerFirstExpressions C P slot c T)

theorem largeInnerFirstExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T : ℝ) (z : Space D) :
    ∀ i, (largeInnerFirstExpressions C P slot c T i).RegularAt z := by
  apply largeInnerSegmentArguments_regular
  exact (liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)

theorem largeInnerFirstExpressions_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (z : Space D)
    (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    (fun i => (largeInnerFirstExpressions C P slot c T i).eval z) = fivePieceFirstArguments C T x := by
  rw [largeInnerFirstExpressions, largeInnerSegmentArguments_value C P slot hc hT hx 0 0 _ z hz]
  rw [liftCallFreeTerminal_eval, hz, largeInnerClockOldExpression_eval, largeInnerGraphLift_first]
  change segmentStatePoint C x 0 0 (T - 0) ((inputMap C) x) =
    segmentStatePoint C x 0 0 T (C.layout x).2.2.2.2.2.2.1
  rw [sub_zero]
  rfl

theorem largeInnerFirstOperation_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    (A : BoundedAnalyticOperation (segmentCount S)) {x : Space a}
    (hx : x ∈ fivePieceClockDomain C c T) (z : Space D)
    (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    (largeInnerFirstOperation C P slot c T A).eval z = A.value (fivePieceFirstArguments C T x) := by
  change A.value _ = _
  rw [largeInnerFirstExpressions_value C P slot hc hT hx z hz]

theorem largeInnerFirstOperation_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    (A : BoundedAnalyticOperation (segmentCount S)) {x : Space a}
    (hx : x ∈ fivePieceEntryDomain C c T A) (z : Space D)
    (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    (largeInnerFirstOperation C P slot c T A).RegularAt z := by
  refine ⟨largeInnerFirstExpressions_regular C P slot c T z, ?_⟩
  rw [largeInnerFirstExpressions_value C P slot hc hT hx.1 z hz]
  exact hx.2

def largeInnerLeftExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T w : ℝ) (A : BoundedAnalyticOperation (segmentCount S)) :
    Fin (segmentCount S) → TerminalExpression P :=
  largeInnerSegmentArguments C P slot c T w 1 (largeInnerFirstOperation C P slot c T A)

theorem largeInnerLeftExpressions_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) {c T : ℝ} (hc : 1 < c) (hT : 0 < T) (w : ℝ)
    (A : BoundedAnalyticOperation (segmentCount S)) {x : Space a}
    (hx : x ∈ fivePieceClockDomain C c T) (z : Space D)
    (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    (fun i => (largeInnerLeftExpressions C P slot c T w A i).eval z) =
      fivePieceLeftArguments C c T w A x := by
  rw [largeInnerLeftExpressions, largeInnerSegmentArguments_value C P slot hc hT hx w 1 _ z hz,
    largeInnerFirstOperation_value C P slot hc hT A hx z hz]
  rfl

theorem largeInnerLeftExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) {c T : ℝ} (hc : 1 < c) (hT : 0 < T) (w : ℝ)
    (A : BoundedAnalyticOperation (segmentCount S)) {x : Space a}
    (hx : x ∈ fivePieceEntryDomain C c T A) (z : Space D)
    (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    ∀ i, (largeInnerLeftExpressions C P slot c T w A i).RegularAt z :=
  largeInnerSegmentArguments_regular C P slot c T w 1 _ z
    (largeInnerFirstOperation_regular C P slot hc hT A hx z hz)

end Hilbert16.RawPackets.AdditiveBActionNormalization
