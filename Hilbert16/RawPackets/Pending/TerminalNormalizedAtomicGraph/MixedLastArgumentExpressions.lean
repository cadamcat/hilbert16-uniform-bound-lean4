import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEmbeddedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
/-! # The last original arguments read the produced middle transfer state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedMiddleTransferExtra (a : ℕ) (S : MixedSpec) (r : ℕ) :=
  ((((2+a)+r)+1)+((a+1)+MixedOriginalArity S))+1

def mixedLastRatioEmbedding (a : ℕ) (S : MixedSpec) (r : ℕ) :
    Fin (a+2) ↪ Fin (a+MixedMiddleTransferExtra a S r) :=
  ((mixedFirstTransferRatioEmbedding a r).trans
    (terminalExtensionOldEmbedding a (((2+a)+r)+1) ((a+1)+MixedOriginalArity S))).trans
      (terminalExtensionOldEmbedding a ((((2+a)+r)+1)+((a+1)+MixedOriginalArity S)) 1)

theorem mixedLastRatioEmbedding_projection {a : ℕ} {S : MixedSpec} {r : ℕ}
    (z : Space (a+MixedMiddleTransferExtra a S r)) :
    (fun j => z (mixedLastRatioEmbedding a S r j)) =
      (fun j => (terminalExtensionOldProjection a (((2+a)+r)+1) ((a+1)+MixedOriginalArity S)
        (terminalExtensionOldProjection a ((((2+a)+r)+1)+((a+1)+MixedOriginalArity S)) 1 z))
          (mixedFirstTransferRatioEmbedding a r j)) := by
  change (fun j => (fun k => (fun l => z
    (terminalExtensionOldEmbedding a ((((2+a)+r)+1)+((a+1)+MixedOriginalArity S)) 1 l))
      (terminalExtensionOldEmbedding a (((2+a)+r)+1) ((a+1)+MixedOriginalArity S) k))
        (mixedFirstTransferRatioEmbedding a r j)) = _
  rw [terminalExtensionOldEmbedding_projection,terminalExtensionOldEmbedding_projection]

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

theorem mixedLastRatioEmbedding_actual (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (x : Space a) :
    (fun j => (Fin.append x ((mixedMiddleTransferGraph C V swapped R hzero).branch x))
      (mixedLastRatioEmbedding a S R.extra j)) = terminalGraphLift (mixedReciprocalRatios C) x := by
  rw [mixedLastRatioEmbedding_projection,mixedMiddleTransferGraph_first]
  exact mixedFirstTransferRatioEmbedding_actual C V.cut R hzero x

def mixedMiddleStateExpression (R : KernelJetRewriting K words) :
    CallFreeTerminalExpression (a+MixedMiddleTransferExtra a S R.extra) :=
  .coordinate (terminalExtensionNewEmbedding a ((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)) 1 0)

def mixedLastArgumentExpressions (R : KernelJetRewriting K words) :
    Fin a → TerminalExpression (mixedMiddleTransferCalls C V R) :=
  fun j => liftCallFreeTerminal (mixedMiddleTransferCalls C V R) (Function.Embedding.refl _)
    (mixedEmbeddedEndpointExpressions C V.cut false (mixedLastRatioEmbedding a S R.extra)
      (mixedMiddleStateExpression (S := S) R) j)

theorem mixedLastArgumentExpressions_regular (R : KernelJetRewriting K words)
    (z : Space (a+MixedMiddleTransferExtra a S R.extra)) :
    ∀ j, (mixedLastArgumentExpressions C V R j).RegularAt z :=
  fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr
    (mixedEmbeddedEndpointExpressions_regular C V.cut false (mixedLastRatioEmbedding a S R.extra)
      (mixedMiddleStateExpression (S := S) R) z trivial j)

/-- On the entire open middle graph base with an interior cut, the
last argument vector is the actual original last endpoint argument.
Its incoming value is the produced scalar coordinate, not a moving-time
solution in a defining expression. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedLastArgumentExpressions_eval (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleTransferGraph C V swapped R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (fun j => (mixedLastArgumentExpressions C V R j).eval
      (Fin.append x ((mixedMiddleTransferGraph C V swapped R hzero).branch x))) =
        mixedDampedEndpointArguments C V.cut false x := by
  let z := Fin.append x ((mixedMiddleTransferGraph C V swapped R hzero).branch x)
  have hstate : (mixedMiddleStateExpression (S := S) R).eval z =
      K.solution x (1-mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) := by
    change (fun j => z (terminalExtensionNewEmbedding a
      ((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)) 1 j)) 0 = _
    rw [terminalExtensionNewEmbedding_projection]
    simp only [z,terminalExtensionNewProjection,ContinuousLinearMap.comp_apply,terminal_lastBlock_append]
    exact mixedMiddleTransferGraph_cut_state C V swapped R hzero hx hcut
  have had := (C.admitted x).mp ((mixedFirstPullbackGraph_base C V.cut R hzero x).mp hx.1).1
  have hh := mixedEmbeddedEndpointExpressions_eval C V.cut false (mixedLastRatioEmbedding a S R.extra)
    (mixedMiddleStateExpression (S := S) R) z x (mixedLastRatioEmbedding_actual C V swapped R hzero x)
    had.1.ne' had.2.1.ne'
  rw [hstate] at hh
  have heq : (fun j => (mixedLastArgumentExpressions C V R j).eval z) =
      (fun j => (mixedEmbeddedEndpointExpressions C V.cut false (mixedLastRatioEmbedding a S R.extra)
        (mixedMiddleStateExpression (S := S) R) j).eval z) := by
    ext j
    exact liftCallFreeTerminal_eval _ _ _ _
  rw [heq]
  simpa only [mixedDampedEndpointArguments,(mixedEndpointTime_endpoints _).2.2.1] using hh

end Hilbert16.RawPackets
