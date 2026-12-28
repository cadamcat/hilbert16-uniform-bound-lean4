import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original and final independent call regimes survive the last pullback -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

theorem mixedLastPullbackCalls_sources (Rfirst Rlast : KernelJetRewriting K words)
    (old : ∀ j, PrimitiveLibraryChartCohortSources (mixedLastArgumentCalls C V Rfirst j).primitive.library)
    (inner : ∀ j, PrimitiveLibraryChartCohortSources (Rlast.call j).primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (mixedLastPullbackCalls C V Rfirst Rlast j).primitive.library :=
  terminalImplicitCallFamily_sources (mixedLastArgumentCalls C V Rfirst) Rlast.call
    (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra) old inner

/-- The whole original and last-reduction coordinate tuples project
back exactly. Independent auxiliary guards and canonical libraries are
retained with their original calls. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:838–871. -/
theorem mixedLastPullbackCalls_regimes (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) (point : ℕ → Space a)
    (hbase : ∀ n, point n ∈ (mixedMiddleTransferGraph C V swapped Rfirst hzero).base)
    (hcut : ∀ n, mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1 < 1/2)
    (old : ∀ j, Nonempty (TerminalCallSequenceRegime (mixedLastArgumentCalls C V Rfirst j)
      (fun n => Fin.append (point n) ((mixedLastArgumentGraph C V swapped Rfirst hzero).branch (point n)))))
    (inner : ∀ j, Nonempty (TerminalCallSequenceRegime (Rlast.call j)
      (fun n => Fin.append (mixedDampedEndpointArguments C V.cut false (point n))
        (Rlast.graph.branch (mixedDampedEndpointArguments C V.cut false (point n)))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedLastPullbackCalls C V Rfirst Rlast j)
      (fun n => Fin.append (point n) ((mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).branch (point n)))) := by
  let G := mixedLastArgumentGraph C V swapped Rfirst hzero
  let H := terminalKernelRewritingValueGraph Rlast hzero
  let ι := mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra
  have heq : (fun n => Fin.append (terminalGraphArguments G (terminalSlotProjection ι) (point n))
      (H.branch (terminalGraphArguments G (terminalSlotProjection ι) (point n)))) =
        (fun n => Fin.append (mixedDampedEndpointArguments C V.cut false (point n))
          (Rlast.graph.branch (mixedDampedEndpointArguments C V.cut false (point n)))) := by
    funext n
    rw [show terminalGraphArguments G (terminalSlotProjection ι) (point n) =
      mixedDampedEndpointArguments C V.cut false (point n) from
        mixedLastArgumentSlots_actual C V swapped Rfirst hzero (hbase n) (hcut n)]
    rfl
  apply terminalImplicitCallFamily_regimes G H (mixedLastArgumentCalls C V Rfirst) Rlast.call ι point old
  rw [heq]
  exact inner

end Hilbert16.RawPackets
