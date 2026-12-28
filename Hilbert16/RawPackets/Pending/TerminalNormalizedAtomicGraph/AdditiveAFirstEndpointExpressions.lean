import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointLocalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Actual first-endpoint arguments from the original independent input -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))

def additiveAExtendedOriginalInputExpression : TerminalExpression P :=
  liftCallFreeTerminal P (Fin.castAddEmb (3 + 2)) (additiveAActionInputExpression C)

theorem additiveAExtendedOriginalInputExpression_regular (z : Space (a + (3 + 2))) :
    (additiveAExtendedOriginalInputExpression C P).RegularAt z :=
  (liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)

theorem additiveAExtendedOriginalInputExpression_eval (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAExtendedOriginalInputExpression C P).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) = K.input x := by
  rw [additiveAExtendedOriginalInputExpression, liftCallFreeTerminal_eval]
  have h : (fun j => (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
      ((Fin.castAddEmb (3 + 2)) j)) = x := funext fun j => Fin.append_left _ _ j
  rw [h, additiveAActionInputExpression_eval]
  exact (C.input_identity x hx.1).symm

/-- The first piece is chosen by the original orientation. Its finite
arguments are the actual original endpoint arguments, with the original
input constructed as a linear expression on the same regular graph.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAFirstEndpointFiniteExpressions_eval (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointFiniteExpressions C P A (additiveAFirstEndpoint S)
      (additiveAExtendedOriginalInputExpression C P) j).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
          additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) x := by
  rw [additiveAExtendedEndpointFiniteExpressions_eval C P A hA _ _ hx,
    additiveAExtendedOriginalInputExpression_eval C P A hA hx,
    ← (additiveAEndpointActionState_ordered C A hA hx).1]
  rfl

theorem additiveAFirstEndpointFastExpressions_eval (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointFastExpressions C P A (additiveAFirstEndpoint S)
      (additiveAExtendedOriginalInputExpression C P) j).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
          additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x := by
  rw [additiveAExtendedEndpointFastExpressions_eval C P A hA _ _ hx,
    additiveAExtendedOriginalInputExpression_eval C P A hA hx,
    ← (additiveAEndpointActionState_ordered C A hA hx).1]
  rfl

theorem additiveAFirstEndpointResidualExpressions_eval (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointResidualExpressions C P A (additiveAFirstEndpoint S) D op
      (additiveAExtendedOriginalInputExpression C P) j).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
          additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op x := by
  rw [additiveAExtendedEndpointResidualExpressions_eval C P A hA _ D op _ hx,
    additiveAExtendedOriginalInputExpression_eval C P A hA hx,
    ← (additiveAEndpointActionState_ordered C A hA hx).1]
  rfl

end Hilbert16.RawPackets
