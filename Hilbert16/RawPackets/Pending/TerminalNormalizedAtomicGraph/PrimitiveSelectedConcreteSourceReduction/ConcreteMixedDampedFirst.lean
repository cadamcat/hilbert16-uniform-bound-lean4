import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFirstTransferGraphs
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedEndpoint
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # First damped transfer from concrete endpoint reductions

The endpoint rewritings already carry concrete plans. The first transfer
extends those calls by one coordinate and keeps the same plans.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {S : MixedSpec} {sequence : ℕ → Space a} {limit : Space a}

theorem mixed_damped_first_transfer_from_forward_endpoints
    (P : AdmittedPrimitive a) (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (V : MixedDampedPreparedSource C sequence limit) (endpoints : V.EndpointPullbacks)
    (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ Q : MixedAuxiliaryRegimeSelection C sequence, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ R : ∀ left : Bool, KernelBoundaryReduction P.kernel words
        (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))),
        (∀ left, (R left).subsequence = σ) ∧
        (∀ left j, PrimitiveLibraryForwardPlanSources
          ((R left).rewriting.call j).primitive.library) ∧
        (∀ left j, Nonempty (TerminalCallSequenceRegime ((R left).rewriting.call j)
          (kernelBoundaryGraphSequence (R left)))) ∧
        Nonempty (LargeTerminalCallRoom V.middleCall
          (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped
            (sequence (Q.subsequence (σ n))))) ∧
        (∀ j, PrimitiveLibraryForwardPlanSources
          (mixedFirstTransferCalls (R true).rewriting j).primitive.library) ∧
        (∀ j, Nonempty (TerminalCallSequenceRegime (mixedFirstTransferCalls (R true).rewriting j)
          (fun n => Fin.append (sequence (Q.subsequence (σ n)))
            ((mixedFirstTransferGraph C V.cut (R true).rewriting hzero).branch
              (sequence (Q.subsequence (σ n))))))) ∧
        ∀ n, sequence (Q.subsequence (σ n)) ∈ P.kernel.domain ∧
          mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
            (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
          mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
            V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) ∧
          (let F := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
           let x := sequence (Q.subsequence (σ n))
           x ∈ F.base ∧ Fin.append x (F.branch x) ∈ F.ambient ∧
             F.equation (Fin.append x (F.branch x)) = 0 ∧
             lastBlockCLM ((2 + a) + (R true).rewriting.extra) 1 (F.branch x) 0 =
               P.kernel.solution x (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
             terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
               (terminalExtensionOldProjection a ((2 + a) + (R true).rewriting.extra) 1
                 (Fin.append x (F.branch x))) = kernelBoundaryGraphSequence (R true) n) := by
  obtain ⟨Q, σ, hσ, R, aligned, hEnds, regimes, room, tail⟩ :=
    mixed_damped_endpoint_reductions_forward P C model working V endpoints words
  let point := fun n => sequence (Q.subsequence (σ n))
  let T := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
  have hbase (n : ℕ) : point n ∈ T.base := by
    apply (mixedFirstPullbackGraph_base C V.cut (R true).rewriting hzero (point n)).mpr
    refine ⟨Q.admitted (σ n), ?_⟩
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
  refine ⟨Q, σ, hσ, R, aligned, hEnds, regimes, room,
    mixedFirstTransferCalls_librarySources (fun L => PrimitiveLibraryForwardPlanSources L)
      (R true).rewriting (hEnds true),
    mixedFirstTransferCalls_regimes C V.cut (R true).rewriting hzero point hbase inner, ?_⟩
  intro n
  obtain ⟨hcut, hmiddle, hidentity⟩ := tail n
  refine ⟨Q.admitted (σ n), hcut, hmiddle, hidentity, hbase n, (T.tied _ (hbase n)).1,
    (T.tied _ (hbase n)).2, ?_, ?_⟩
  · rw [mixedFirstTransferGraph_branch C V.cut (R true).rewriting hzero (hbase n),
      terminal_lastBlock_append]
    exact hidentity.2.1
  · exact (mixedFirstTransferGraph_inner C V.cut (R true).rewriting hzero (hbase n)).trans
      (congrFun heq n)

theorem mixed_damped_first_transfer_from_endpoints
    (P : AdmittedPrimitive a) (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (V : MixedDampedPreparedSource C sequence limit) (endpoints : V.EndpointPullbacks)
    (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ Q : MixedAuxiliaryRegimeSelection C sequence, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ R : ∀ left : Bool, KernelBoundaryReduction P.kernel words
        (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))),
        (∀ left, (R left).subsequence = σ) ∧
        (∀ left j, PrimitiveLibraryConcretePlanSources
          ((R left).rewriting.call j).primitive.library) ∧
        (∀ left j, Nonempty (TerminalCallSequenceRegime ((R left).rewriting.call j)
          (kernelBoundaryGraphSequence (R left)))) ∧
        Nonempty (LargeTerminalCallRoom V.middleCall
          (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped
            (sequence (Q.subsequence (σ n))))) ∧
        (∀ j, PrimitiveLibraryConcretePlanSources
          (mixedFirstTransferCalls (R true).rewriting j).primitive.library) ∧
        (∀ j, Nonempty (TerminalCallSequenceRegime (mixedFirstTransferCalls (R true).rewriting j)
          (fun n => Fin.append (sequence (Q.subsequence (σ n)))
            ((mixedFirstTransferGraph C V.cut (R true).rewriting hzero).branch
              (sequence (Q.subsequence (σ n))))))) ∧
        ∀ n, sequence (Q.subsequence (σ n)) ∈ P.kernel.domain ∧
          mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
            (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
          mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
            V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) ∧
          (let F := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
           let x := sequence (Q.subsequence (σ n))
           x ∈ F.base ∧ Fin.append x (F.branch x) ∈ F.ambient ∧
             F.equation (Fin.append x (F.branch x)) = 0 ∧
             lastBlockCLM ((2 + a) + (R true).rewriting.extra) 1 (F.branch x) 0 =
               P.kernel.solution x (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
             terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
               (terminalExtensionOldProjection a ((2 + a) + (R true).rewriting.extra) 1
                 (Fin.append x (F.branch x))) = kernelBoundaryGraphSequence (R true) n) := by
  obtain ⟨Q, σ, hσ, R, aligned, forward, regimes, room, first, remainder⟩ :=
    mixed_damped_first_transfer_from_forward_endpoints P C model working V endpoints words hzero
  exact ⟨Q, σ, hσ, R, aligned, fun left j => (forward left j).concretePlans, regimes, room,
    fun j => (first j).concretePlans, remainder⟩

end Hilbert16.RawPackets
