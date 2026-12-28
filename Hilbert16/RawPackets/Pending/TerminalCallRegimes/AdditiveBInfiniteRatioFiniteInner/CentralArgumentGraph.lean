import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentBlockCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.GuardedGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LeftOperationExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # The central independent argument block after the left ordinary strip -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (k : ℕ) (T : ℝ) (hT : 0 < T) (leftOp : BoundedAnalyticOperation (segmentCount S))

def leftGuardGraph : RegularGraph a 7 :=
  guardedGraph (cutLogGraph C k T hT)
    {z | (leftOperationExpression C Fin.elim0 (Function.Embedding.refl _) k T leftOp).RegularAt z}
    (terminalExpression_regular_open _)

def centralGraphArguments : Fin (bDim S) → CallFreeTerminalExpression (a + 7) :=
  centralAfterLeftArguments C Fin.elim0 (Function.Embedding.refl _) k T leftOp

theorem centralGraphArguments_regular (z : Space (a + 7))
    (hz : z ∈ (leftGuardGraph C k T hT leftOp).ambient) :
    ∀ j, (centralGraphArguments C k T leftOp j).RegularAt z :=
  centralArgumentExpressions_regular C Fin.elim0 (Function.Embedding.refl _) k T _ z hz.2

def centralArgumentGraph : RegularGraph a (7 + bDim S) :=
  terminalRegularGraphExtension (leftGuardGraph C k T hT leftOp)
    (centralGraphArguments C k T leftOp) (centralGraphArguments_regular C k T hT leftOp)

def centralGraphEquations : Fin (7 + bDim S) → CallFreeTerminalExpression (a + (7 + bDim S)) :=
  terminalExtensionEquationExpressions (cutLogExpressions C k T) (centralGraphArguments C k T leftOp)

theorem centralArgumentGraph_finite (z : Space (a + (7 + bDim S)))
    (hz : z ∈ (centralArgumentGraph C k T hT leftOp).ambient) :
    ∀ j, (centralGraphEquations C k T leftOp j).RegularAt z ∧
      (centralGraphEquations C k T leftOp j).eval z =
        (centralArgumentGraph C k T hT leftOp).equation z j :=
  terminalExtensionEquationExpressions_finite (leftGuardGraph C k T hT leftOp)
    (cutLogExpressions C k T) (fun z _ j => cutLogGraph_finite_equations C k T hT z j)
    (centralGraphArguments C k T leftOp) (centralGraphArguments_regular C k T hT leftOp) z hz

theorem centralArgumentGraph_branch (x : Space a) :
    (centralArgumentGraph C k T hT leftOp).branch x = Fin.append (cutLogBranch C k T x)
      (fun j => (centralGraphArguments C k T leftOp j).eval (cutLogLift C k T x)) := rfl

theorem centralArgumentGraph_old (x : Space a) :
    terminalExtensionOldProjection a 7 (bDim S)
      (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x)) = cutLogLift C k T x := by
  rw [centralArgumentGraph_branch, extensionOldProjection_append]
  rfl

theorem centralArgumentGraph_call (pc : AdmittedPrimitive (bDim S)) (x : Space a) :
    (argumentBlockCall a 7 pc).arguments
      (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x)) =
        fun j => (centralGraphArguments C k T leftOp j).eval (cutLogLift C k T x) := by
  rw [centralArgumentGraph_branch, argumentBlockCall_append]

theorem centralArgumentGraph_base (x : Space a) :
    x ∈ (centralArgumentGraph C k T hT leftOp).base ↔ x ∈ cutDomain C k T ∧
      (leftOperationExpression C Fin.elim0 (Function.Embedding.refl _) k T leftOp).RegularAt
        (cutLogLift C k T x) := Iff.rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
