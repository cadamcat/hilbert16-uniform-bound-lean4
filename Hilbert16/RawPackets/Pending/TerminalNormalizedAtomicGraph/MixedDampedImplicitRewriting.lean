import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # All original damped mixed jets on the same finite full transfer graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

def mixedDampedImplicitRewriting (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :
    KernelJetRewriting K words :=
  terminalImplicitKernelRewriting words (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero)
    (fun _ hx => hx.2.1) (mixedLastTransferEquations C V swapped Rfirst Rlast hzero)
    (fun _ hz => mixedInteriorTransferEquations_finite C V swapped Rfirst Rlast hzero hz)
    (fun _ hz => mixedInteriorTransferCalls_admitted C V swapped Rfirst Rlast hzero hz)
    (mixedInteriorTransferValue C V Rfirst Rlast) (fun _ _ => trivial)
    (fun _ hx => mixedInteriorTransferValue_eval C V swapped Rfirst Rlast hzero hx)

/-- The full original transfer and ALL requested independent derivatives
are expressed on the SAME finite graph and source call family. The base,
branch and original equation map remain literal; only the independent
nonzero determinant guard is added. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
theorem mixedDampedImplicitRewriting_graph (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) :
    (mixedDampedImplicitRewriting C V swapped Rfirst Rlast hzero).graph.base =
      (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).base ∧
    (mixedDampedImplicitRewriting C V swapped Rfirst Rlast hzero).graph.branch =
      (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).branch ∧
    (mixedDampedImplicitRewriting C V swapped Rfirst Rlast hzero).graph.equation =
      (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).equation := ⟨rfl,rfl,rfl⟩

end Hilbert16.RawPackets
