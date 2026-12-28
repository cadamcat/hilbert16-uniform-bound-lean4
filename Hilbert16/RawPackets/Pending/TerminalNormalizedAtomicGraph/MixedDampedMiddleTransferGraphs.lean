import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFirstTransferGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Same-source middle state graphs on the common actual endpoint reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.MiddleTransferGraphs
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a)))
    (hzero : [] ∈ words) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C sequence, ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∃ R : ∀ left : Bool, KernelBoundaryReduction K words
      (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))),
      (∀ left, (R left).subsequence = σ) ∧
      (∀ left j, PrimitiveLibraryChartCohortSources ((R left).rewriting.call j).primitive.library) ∧
      (∀ left j, Nonempty (TerminalCallSequenceRegime ((R left).rewriting.call j)
        (kernelBoundaryGraphSequence (R left)))) ∧
      Nonempty (LargeTerminalCallRoom V.middleCall
        (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence (σ n))))) ∧
      (∀ j, PrimitiveLibraryChartCohortSources (mixedFirstTransferCalls (R true).rewriting j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (mixedFirstTransferCalls (R true).rewriting j)
        (fun n => Fin.append (sequence (Q.subsequence (σ n)))
          ((mixedFirstTransferGraph C V.cut (R true).rewriting hzero).branch
            (sequence (Q.subsequence (σ n))))))) ∧
      (∀ j, PrimitiveLibraryChartCohortSources (mixedMiddleTransferCalls C V (R true).rewriting j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (mixedMiddleTransferCalls C V (R true).rewriting j)
        (fun n => Fin.append (sequence (Q.subsequence (σ n)))
          ((mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero).branch
            (sequence (Q.subsequence (σ n))))))) ∧
      ∀ n, sequence (Q.subsequence (σ n)) ∈ K.domain ∧
        mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
          (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
        mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
          V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) ∧
        (let F := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
         let x := sequence (Q.subsequence (σ n))
         x ∈ F.base ∧ Fin.append x (F.branch x) ∈ F.ambient ∧
           F.equation (Fin.append x (F.branch x)) = 0 ∧
           lastBlockCLM ((2+a)+(R true).rewriting.extra) 1 (F.branch x) 0 =
             K.solution x (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
           terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
             (terminalExtensionOldProjection a ((2+a)+(R true).rewriting.extra) 1
               (Fin.append x (F.branch x))) = kernelBoundaryGraphSequence (R true) n) ∧
        (let M := mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero
         let x := sequence (Q.subsequence (σ n))
         x ∈ M.base ∧ Fin.append x (M.branch x) ∈ M.ambient ∧
           M.equation (Fin.append x (M.branch x)) = 0 ∧
           lastBlockCLM ((((2+a)+(R true).rewriting.extra)+1)+((a+1)+MixedOriginalArity S)) 1
             (M.branch x) 0 = K.solution x (1-mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
           terminalExtensionNewProjection a (((2+a)+(R true).rewriting.extra)+1) ((a+1)+MixedOriginalArity S)
             (terminalExtensionOldProjection a ((((2+a)+(R true).rewriting.extra)+1)+((a+1)+MixedOriginalArity S)) 1
               (Fin.append x (M.branch x))) = mixedDampedMiddleAnchor C V.cut Q.swapped x)

/-- Append the SAME middle call and its output state without changing
the common endpoint reductions or subsequence. The full independent
call room, old endpoint graph, source libraries and actual old states
are retained together. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_middle_transfer_graphs
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a)))
    (hzero : [] ∈ words) (first : V.FirstTransferGraphs words hzero) :
    V.MiddleTransferGraphs words hzero := by
  obtain ⟨Q,σ,hσ,R,aligned,sources,regimes,room,firstSources,firstRegimes,tail⟩ := first
  let point := fun n => sequence (Q.subsequence (σ n))
  have hfirst (n : ℕ) : point n ∈ (mixedFirstTransferGraph C V.cut (R true).rewriting hzero).base :=
    (tail n).2.2.2.2.1
  have hcut (n : ℕ) := (tail n).2.1
  have hbase (n : ℕ) : point n ∈ (mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero).base :=
    mixedMiddleCallGraph_base_of_actual C V Q.swapped (R true).rewriting hzero
      (hfirst n) (hcut n) (tail n).2.2.1
  have middleRegimes := mixedMiddleCallCalls_regimes C V Q.swapped (R true).rewriting hzero point
    hfirst hcut firstRegimes room
  refine ⟨Q,σ,hσ,R,aligned,sources,regimes,room,firstSources,firstRegimes,
    mixedMiddleTransferCalls_sources C V (R true).rewriting firstSources,
    mixedMiddleTransferCalls_regimes C V Q.swapped (R true).rewriting hzero point middleRegimes,?_⟩
  intro n
  obtain ⟨hx,hc,hmiddle,hidentity,hfirstFacts⟩ := tail n
  let M := mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero
  refine ⟨hx,hc,hmiddle,hidentity,hfirstFacts,hbase n,(M.tied _ (hbase n)).1,(M.tied _ (hbase n)).2,?_,?_⟩
  · exact mixedMiddleTransferGraph_cut_state C V Q.swapped (R true).rewriting hzero (hbase n) hc
  · exact mixedMiddleTransferGraph_anchor C V Q.swapped (R true).rewriting hzero (hfirst n) hc

end Hilbert16.RawPackets
