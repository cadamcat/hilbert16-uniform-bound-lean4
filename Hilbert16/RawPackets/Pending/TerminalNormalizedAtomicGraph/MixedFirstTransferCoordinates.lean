import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEmbeddedMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
/-! # Literal old coordinates and reciprocal ratios inside the first state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

def mixedFirstTransferRatioEmbedding (a r : ℕ) : Fin (a+2) ↪ Fin (a+(((2+a)+r)+1)) :=
  ((terminalExtensionOldEmbedding a 2 a).trans
    (terminalExtensionOldEmbedding a (2+a) r)).trans
      (terminalExtensionOldEmbedding a ((2+a)+r) 1)

theorem mixedFirstTransferRatioEmbedding_projection {a r : ℕ} (z : Space (a+(((2+a)+r)+1))) :
    (fun j => z (mixedFirstTransferRatioEmbedding a r j)) =
      terminalExtensionOldProjection a 2 a
        (terminalExtensionOldProjection a (2+a) r
          (terminalExtensionOldProjection a ((2+a)+r) 1 z)) := by
  change (fun j => (fun k => (fun l => z (terminalExtensionOldEmbedding a ((2+a)+r) 1 l))
    (terminalExtensionOldEmbedding a (2+a) r k)) (terminalExtensionOldEmbedding a 2 a j)) = _
  rw [terminalExtensionOldEmbedding_projection,terminalExtensionOldEmbedding_projection,
    terminalExtensionOldEmbedding_projection]

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))}

/-- Every original coordinate and both reciprocal ratios are recovered
literally from the first transfer graph. No identity between independent
source inputs is imposed. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedFirstTransferRatioEmbedding_actual (A : ℝ) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (x : Space a) :
    (fun j => (Fin.append x ((mixedFirstTransferGraph C A R hzero).branch x))
      (mixedFirstTransferRatioEmbedding a R.extra j)) =
        terminalGraphLift (mixedReciprocalRatios C) x := by
  rw [mixedFirstTransferRatioEmbedding_projection,mixedFirstTransferGraph,
    terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]
  change terminalExtensionOldProjection a 2 a
    (terminalExtensionOldProjection a (2+a) R.extra
      (Fin.append x (Fin.append ((mixedReciprocalFirstArgumentGraph C A).branch x)
        ((terminalKernelRewritingValueGraph R hzero).branch
          (terminalGraphArguments (mixedReciprocalFirstArgumentGraph C A)
            (terminalSlotProjection (mixedFirstArgumentSlots a)) x))))) = _
  rw [terminalExtensionOldProjection_append,mixedReciprocalFirstArgumentGraph,
    terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]
  rfl

def mixedFirstTransferStateExpression (R : KernelJetRewriting K words) :
    CallFreeTerminalExpression (a+(((2+a)+R.extra)+1)) :=
  .coordinate (terminalExtensionNewEmbedding a ((2+a)+R.extra) 1 0)

theorem mixedFirstTransferStateExpression_eval (A : ℝ) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (x : Space a) :
    (mixedFirstTransferStateExpression R).eval (Fin.append x ((mixedFirstTransferGraph C A R hzero).branch x)) =
      lastBlockCLM ((2+a)+R.extra) 1 ((mixedFirstTransferGraph C A R hzero).branch x) 0 := by
  change (fun j => (Fin.append x ((mixedFirstTransferGraph C A R hzero).branch x))
    (terminalExtensionNewEmbedding a ((2+a)+R.extra) 1 j)) 0 = _
  rw [terminalExtensionNewEmbedding_projection]
  simp only [terminalExtensionNewProjection,ContinuousLinearMap.comp_apply,terminal_lastBlock_append]

end Hilbert16.RawPackets
