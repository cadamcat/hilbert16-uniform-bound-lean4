import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # The last reduction gives the full original transfer as a scalar state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

/-- The last endpoint transfer is the original full transfer throughout
the sequential open base with an interior cut. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedLastPullbackValue_transfer (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedLastPullbackValue C V Rfirst Rlast hzero).eval
      (Fin.append x ((mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).branch x)) = K.transfer x := by
  have hb := (mixedLastPullbackGraph_base C V swapped Rfirst Rlast hzero x hcut).mp hx
  have hfirst : x ∈ (mixedFirstTransferGraph C V.cut Rfirst hzero).base := hb.1.1
  have hold := ((mixedFirstPullbackGraph_base C V.cut Rfirst hzero x).mp hfirst).1
  have had := (C.admitted x).mp hold
  let δ := mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds V.cut _ _ V.cut_positive.le had.1 had.2.1).1,by linarith only [hcut]⟩
  have hendpoint := mixed_endpoint_transfer_identity C δ false x hold hδ (Rlast.old_domain hb.2)
  rw [mixedLastPullbackValue_eval C V swapped Rfirst Rlast hzero hx hcut]
  exact hendpoint.trans ((congrArg (K.solution x) (mixedEndpointTime_endpoints δ).2.2.2).trans
    (K.transfer_identity x hold).symm)

def mixedLastTransferGraph (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalExpressionGraphExtension (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero)
    (fun _ : Fin 1 => mixedLastPullbackValue C V Rfirst Rlast hzero)
    (fun _ hz _ => mixedLastPullbackValue_regular C V swapped Rfirst Rlast hzero hz)

def mixedLastTransferCalls (Rfirst Rlast : KernelJetRewriting K words) :=
  fun j => terminalExtendCall 1 (mixedLastPullbackCalls C V Rfirst Rlast j)

def mixedLastTransferEquations (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalStateEquationExpressions (mixedLastPullbackEquations C V swapped Rfirst Rlast hzero)
    (fun _ : Fin 1 => mixedLastPullbackValue C V Rfirst Rlast hzero)

theorem mixedLastTransferEquations_finite (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+((MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra)+1))}
    (hz : z ∈ (mixedLastTransferGraph C V swapped Rfirst Rlast hzero).ambient) :
    ∀ j, (mixedLastTransferEquations C V swapped Rfirst Rlast hzero j).RegularAt z ∧
      (mixedLastTransferEquations C V swapped Rfirst Rlast hzero j).eval z =
        (mixedLastTransferGraph C V swapped Rfirst Rlast hzero).equation z j :=
  terminalStateEquationExpressions_finite (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero)
    (mixedLastPullbackEquations C V swapped Rfirst Rlast hzero)
    (fun _ hy => mixedLastPullbackEquations_finite C V swapped Rfirst Rlast hzero hy)
    (fun _ : Fin 1 => mixedLastPullbackValue C V Rfirst Rlast hzero)
    (fun _ hy _ => mixedLastPullbackValue_regular C V swapped Rfirst Rlast hzero hy) z hz

theorem mixedLastTransferCalls_admitted (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+((MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra)+1))}
    (hz : z ∈ (mixedLastTransferGraph C V swapped Rfirst Rlast hzero).ambient) :
    ∀ j, (mixedLastTransferCalls C V Rfirst Rlast j).arguments z ∈
      (mixedLastTransferCalls C V Rfirst Rlast j).primitive.kernel.domain := by
  intro j
  rw [mixedLastTransferCalls,terminalExtendCall_arguments]
  exact mixedLastPullbackCalls_admitted C V swapped Rfirst Rlast hzero hz j

theorem mixedLastTransferGraph_branch_actual (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedLastTransferGraph C V swapped Rfirst Rlast hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedLastTransferGraph C V swapped Rfirst Rlast hzero).branch x =
      Fin.append ((mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).branch x)
        (fun _ : Fin 1 => K.transfer x) := by
  rw [mixedLastTransferGraph,terminalExpressionGraphExtension_branch]
  apply congrArg (Fin.append ((mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).branch x))
  funext j
  exact mixedLastPullbackValue_transfer C V swapped Rfirst Rlast hzero hx hcut

end Hilbert16.RawPackets
