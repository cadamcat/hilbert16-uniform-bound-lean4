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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointReductions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual first argument graphs linked to the same complete endpoint reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.EndpointArgumentGraphs
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a))) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C sequence, ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∃ R : ∀ left : Bool, KernelBoundaryReduction K words
      (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))),
      (∀ left, (R left).subsequence = σ) ∧
      (∀ left j, PrimitiveLibraryChartCohortSources ((R left).rewriting.call j).primitive.library) ∧
      (∀ left j, Nonempty (TerminalCallSequenceRegime ((R left).rewriting.call j)
        (kernelBoundaryGraphSequence (R left)))) ∧
      Nonempty (LargeTerminalCallRoom V.middleCall
        (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence (σ n))))) ∧
      ∀ n, sequence (Q.subsequence (σ n)) ∈ K.domain ∧
        mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
          (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
        mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
          V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) ∧
        (let F := mixedReciprocalFirstArgumentGraph C V.cut
         let x := sequence (Q.subsequence (σ n))
         x ∈ F.base ∧ Fin.append x (F.branch x) ∈ F.ambient ∧
           F.equation (Fin.append x (F.branch x)) = 0 ∧
           lastBlockCLM 2 a (F.branch x) = mixedDampedEndpointArguments C V.cut true x ∧
           lastBlockCLM 2 a (F.branch x) ∈ (R true).rewriting.graph.base)

/-- The finite argument graph is constructed on the SAME source and
cut as both complete endpoint reductions. At every retained anchor its
actual first argument vector lies in the actual first reduction's base.
The auxiliary graph, middle independent room and all endpoint identities
survive on the identical common index map.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_endpoint_argument_graphs
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a)))
    (endpoints : V.EndpointReductions words) : V.EndpointArgumentGraphs words := by
  obtain ⟨Q,σ,hσ,R,aligned,sources,regimes,room,tail⟩ := endpoints
  refine ⟨Q,σ,hσ,R,aligned,sources,regimes,room,?_⟩
  intro n
  let x := sequence (Q.subsequence (σ n))
  have hx : x ∈ K.domain := Q.admitted (σ n)
  have hbranch : lastBlockCLM 2 a ((mixedReciprocalFirstArgumentGraph C V.cut).branch x) =
      mixedDampedEndpointArguments C V.cut true x := by
    rw [mixedReciprocalFirstArgumentGraph_branch C V.cut hx,terminal_lastBlock_append]
  have hbase : mixedDampedEndpointArguments C V.cut true x ∈ (R true).rewriting.graph.base := by
    have hb := (R true).admissible n
    simpa only [aligned true] using hb
  exact ⟨hx,(tail n).1,(tail n).2.1,(tail n).2.2,hx,
    ((mixedReciprocalFirstArgumentGraph C V.cut).tied x hx).1,
    ((mixedReciprocalFirstArgumentGraph C V.cut).tied x hx).2,hbranch,hbranch.symm ▸ hbase⟩

end Hilbert16.RawPackets
