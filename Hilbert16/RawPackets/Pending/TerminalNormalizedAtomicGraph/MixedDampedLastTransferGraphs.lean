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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleTransferGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # One actual full transfer graph on the same endpoint reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.LastTransferGraphs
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
      (∀ j, PrimitiveLibraryChartCohortSources
        (mixedLastTransferCalls C V (R true).rewriting (R false).rewriting j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime
        (mixedLastTransferCalls C V (R true).rewriting (R false).rewriting j)
        (fun n => Fin.append (sequence (Q.subsequence (σ n)))
          ((mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).branch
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
               (Fin.append x (M.branch x))) = mixedDampedMiddleAnchor C V.cut Q.swapped x) ∧
        (let T := mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero
         let x := sequence (Q.subsequence (σ n))
         x ∈ T.base ∧ Fin.append x (T.branch x) ∈ T.ambient ∧
           T.equation (Fin.append x (T.branch x)) = 0 ∧
           (mixedInteriorTransferValue C V (R true).rewriting (R false).rewriting).eval
             (Fin.append x (T.branch x)) = K.transfer x ∧
           terminalImplicitGraphProjection
             (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) (R true).rewriting.extra))
             (terminalExtensionOldProjection a
               (MixedLastArgumentExtra a S (R true).rewriting.extra+(R false).rewriting.extra) 1
               (Fin.append x (T.branch x))) = kernelBoundaryGraphSequence (R false) n)

/-- Pull back the SAME actual last endpoint reduction and append its
output on an open original cut domain. Both endpoint reductions, all
prior state graphs, source libraries and independent chambers stay on
the same subsequence. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_last_transfer_graphs
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a)))
    (hzero : [] ∈ words) (middle : V.MiddleTransferGraphs words hzero) :
    V.LastTransferGraphs words hzero := by
  obtain ⟨Q,σ,hσ,R,aligned,sources,regimes,room,firstSources,firstRegimes,middleSources,middleRegimes,tail⟩ := middle
  let point := fun n => sequence (Q.subsequence (σ n))
  have hmiddle (n : ℕ) : point n ∈
      (mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero).base :=
    (tail n).2.2.2.2.2.1
  have hcut (n : ℕ) := (tail n).2.1
  have hpull (n : ℕ) : point n ∈
      (mixedLastPullbackGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).base := by
    apply (mixedLastPullbackGraph_base C V Q.swapped (R true).rewriting (R false).rewriting hzero _ (hcut n)).mpr
    refine ⟨hmiddle n,?_⟩
    simpa only [aligned false] using (R false).admissible n
  have hbase (n : ℕ) : point n ∈
      (mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).base :=
    mixedInteriorTransferGraph_base_of_actual C V Q.swapped (R true).rewriting (R false).rewriting hzero
      (hpull n) (hcut n)
  have heq : (fun n => Fin.append (mixedDampedEndpointArguments C V.cut false (point n))
      ((R false).rewriting.graph.branch (mixedDampedEndpointArguments C V.cut false (point n)))) =
        kernelBoundaryGraphSequence (R false) := by
    funext n
    unfold kernelBoundaryGraphSequence
    rw [aligned false]
  have inner (j : Fin (R false).rewriting.callCount) : Nonempty (TerminalCallSequenceRegime
      ((R false).rewriting.call j)
      (fun n => Fin.append (mixedDampedEndpointArguments C V.cut false (point n))
        ((R false).rewriting.graph.branch (mixedDampedEndpointArguments C V.cut false (point n))))) := by
    rw [heq]
    exact regimes false j
  have argRegimes := mixedLastArgumentCalls_regimes C V Q.swapped (R true).rewriting hzero point middleRegimes
  have pullRegimes := mixedLastPullbackCalls_regimes C V Q.swapped (R true).rewriting (R false).rewriting
    hzero point hmiddle hcut argRegimes inner
  refine ⟨Q,σ,hσ,R,aligned,sources,regimes,room,firstSources,firstRegimes,middleSources,middleRegimes,
    mixedLastTransferCalls_sources C V (R true).rewriting (R false).rewriting
      (mixedLastArgumentCalls_sources C V (R true).rewriting middleSources) (sources false),
    mixedLastTransferCalls_regimes C V Q.swapped (R true).rewriting (R false).rewriting hzero point pullRegimes,?_⟩
  intro n
  obtain ⟨hx,hc,ha,hi,hfirstFacts,hmiddleFacts⟩ := tail n
  let T := mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero
  refine ⟨hx,hc,ha,hi,hfirstFacts,hmiddleFacts,hbase n,(T.tied _ (hbase n)).1,(T.tied _ (hbase n)).2,?_,?_⟩
  · exact mixedInteriorTransferValue_eval C V Q.swapped (R true).rewriting (R false).rewriting hzero (hbase n)
  · exact (mixedLastTransferGraph_inner C V Q.swapped (R true).rewriting (R false).rewriting hzero
      (hmiddle n) hc).trans (congrFun heq n)

end Hilbert16.RawPackets
