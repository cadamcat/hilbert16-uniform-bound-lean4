import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
/-! # All original damped mixed jets on the same finite full transfer graph -/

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

end Hilbert16.RawPackets
