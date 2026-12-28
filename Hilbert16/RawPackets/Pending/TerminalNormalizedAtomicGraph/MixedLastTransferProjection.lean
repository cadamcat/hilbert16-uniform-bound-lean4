import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Literal endpoint and middle coordinates in the full transfer graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

theorem mixedLastTransferGraph_middle (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) (x : Space a) :
    terminalExtensionOldProjection a (MixedMiddleTransferExtra a S Rfirst.extra) a
      (terminalExtensionOldProjection a (MixedLastArgumentExtra a S Rfirst.extra) Rlast.extra
        (terminalExtensionOldProjection a (MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra) 1
          (Fin.append x ((mixedLastTransferGraph C V swapped Rfirst Rlast hzero).branch x)))) =
            Fin.append x ((mixedMiddleTransferGraph C V swapped Rfirst hzero).branch x) := by
  rw [mixedLastTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append,
    mixedLastPullbackGraph,terminalImplicitGraphPullback_old,
    mixedLastArgumentGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]

/-- The complete SAME last endpoint reduction, including every auxiliary
coordinate, is recovered literally from the full transfer graph.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem mixedLastTransferGraph_inner (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleTransferGraph C V swapped Rfirst hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    terminalImplicitGraphProjection
      (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra))
      (terminalExtensionOldProjection a (MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra) 1
        (Fin.append x ((mixedLastTransferGraph C V swapped Rfirst Rlast hzero).branch x))) =
          Fin.append (mixedDampedEndpointArguments C V.cut false x)
            (Rlast.graph.branch (mixedDampedEndpointArguments C V.cut false x)) := by
  rw [mixedLastTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append,
    mixedLastPullbackGraph,terminalImplicitGraphPullback_inner,
    mixedLastArgumentSlots_actual C V swapped Rfirst hzero hx hcut]
  rfl

theorem mixedLastTransferCalls_sources (Rfirst Rlast : KernelJetRewriting K words)
    (old : ∀ j, PrimitiveLibraryChartCohortSources (mixedLastArgumentCalls C V Rfirst j).primitive.library)
    (inner : ∀ j, PrimitiveLibraryChartCohortSources (Rlast.call j).primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (mixedLastTransferCalls C V Rfirst Rlast j).primitive.library :=
  mixedLastPullbackCalls_sources C V Rfirst Rlast old inner

theorem mixedLastTransferCalls_regimes (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) (point : ℕ → Space a)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (mixedLastPullbackCalls C V Rfirst Rlast j)
      (fun n => Fin.append (point n) ((mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).branch (point n))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedLastTransferCalls C V Rfirst Rlast j)
      (fun n => Fin.append (point n) ((mixedLastTransferGraph C V swapped Rfirst Rlast hzero).branch (point n)))) := by
  intro j
  obtain ⟨room⟩ := regimes j
  refine ⟨terminalExtendedCallRegime 1 (mixedLastPullbackCalls C V Rfirst Rlast j) _ _ ?_ room⟩
  intro n
  rw [mixedLastTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]

end Hilbert16.RawPackets
