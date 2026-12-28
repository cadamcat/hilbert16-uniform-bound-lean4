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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFirstArgumentReductionGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstArgumentGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual cut-state graphs on the same complete endpoint reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.FirstTransferGraphs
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
               (Fin.append x (F.branch x))) = kernelBoundaryGraphSequence (R true) n)

/-- Pull back the SAME actual first reduction, then append its transfer
as a regular triangular state. Its value is the actual old cut state at
every common anchor. Both reductions, all source libraries, every
independent regime and the SAME middle call room are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_first_transfer_graphs
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a)))
    (hzero : [] ∈ words) (arguments : V.EndpointArgumentGraphs words) : V.FirstTransferGraphs words hzero := by
  obtain ⟨Q,σ,hσ,R,aligned,sources,regimes,room,tail⟩ := arguments
  let point := fun n => sequence (Q.subsequence (σ n))
  let T := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
  have hbase (n : ℕ) : point n ∈ T.base := by
    apply (mixedFirstPullbackGraph_base C V.cut (R true).rewriting hzero (point n)).mpr
    refine ⟨(tail n).1,?_⟩
    have hb := (R true).admissible n
    simpa only [aligned true] using hb
  have heq : (fun n => Fin.append (mixedDampedEndpointArguments C V.cut true (point n))
      ((R true).rewriting.graph.branch (mixedDampedEndpointArguments C V.cut true (point n)))) =
        kernelBoundaryGraphSequence (R true) := by
    funext n
    unfold kernelBoundaryGraphSequence
    rw [aligned true]
  have inner (j : Fin (R true).rewriting.callCount) : Nonempty (TerminalCallSequenceRegime
      ((R true).rewriting.call j)
      (fun n => Fin.append (mixedDampedEndpointArguments C V.cut true (point n))
        ((R true).rewriting.graph.branch (mixedDampedEndpointArguments C V.cut true (point n))))) := by
    rw [heq]
    exact regimes true j
  refine ⟨Q,σ,hσ,R,aligned,sources,regimes,room,
    mixedFirstTransferCalls_sources (R true).rewriting (sources true),
    mixedFirstTransferCalls_regimes C V.cut (R true).rewriting hzero point hbase inner,?_⟩
  intro n
  obtain ⟨hx,hcut,hmiddle,hidentity,_⟩ := tail n
  refine ⟨hx,hcut,hmiddle,hidentity,hbase n,(T.tied _ (hbase n)).1,(T.tied _ (hbase n)).2,?_,?_⟩
  · rw [mixedFirstTransferGraph_branch C V.cut (R true).rewriting hzero (hbase n),terminal_lastBlock_append]
    exact hidentity.2.1
  · exact (mixedFirstTransferGraph_inner C V.cut (R true).rewriting hzero (hbase n)).trans (congrFun heq n)

end Hilbert16.RawPackets
