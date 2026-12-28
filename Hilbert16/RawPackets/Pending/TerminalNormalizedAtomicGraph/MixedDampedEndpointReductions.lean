import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointClockBound
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedOneBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Complete first and last mixed reductions with one common subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedDampedPreparedSource.EndpointReductions
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    {sequence : ℕ → Space a} {limit : Space a}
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
      ∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
          (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
        mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
          V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n)))

/-- Choose the first endpoint reduction, then reduce the last endpoint
on that selected sequence. Restrict the first reduction to the last
selection, retaining both literal rewritings and their source libraries.
Both reductions then have the identical index map and the SAME middle
source, cut, independent room and actual auxiliary graph.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_endpoint_reductions
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) {S : MixedSpec} (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C) {sequence : ℕ → Space a} {limit : Space a}
    (V : MixedDampedPreparedSource C sequence limit) (endpoints : V.EndpointPullbacks)
    (words : Finset (List (Fin a))) : V.EndpointReductions words := by
  obtain ⟨Q,⟨room⟩,tail⟩ := endpoints
  let point := fun (left : Bool) n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))
  have had (left : Bool) (n : ℕ) : point left n ∈ P.kernel.domain := ((tail n).2.2.1 left).1
  have hb (left : Bool) : ∃ i : Fin 2, BddAbove (Set.range fun n => P.model.clock i (point left n)) := by
    simpa only [model] using mixed_damped_endpoint_one_bounded_clock V Q left
  obtain ⟨R₁,hs₁,hr₁⟩ := mixed_one_bounded_clock_source_reduction finiteRatio P C model
    (point true) (had true) (hb true) words
  have hb₂ : ∃ i : Fin 2, BddAbove (Set.range fun n => P.model.clock i (point false (R₁.subsequence n))) := by
    obtain ⟨i,M,hM⟩ := hb false
    refine ⟨i,M,?_⟩
    rintro y ⟨n,rfl⟩
    exact hM (Set.mem_range_self (R₁.subsequence n))
  obtain ⟨R₂,hs₂,hr₂⟩ := mixed_one_bounded_clock_source_reduction finiteRatio P C model
    (point false ∘ R₁.subsequence) (fun n => had false (R₁.subsequence n)) hb₂ words
  let first := kernelBoundaryReductionAlong R₁ R₂.subsequence R₂.strictMono
  let last := kernelBoundaryReductionFromSubsequence R₁.subsequence R₁.strictMono R₂
  let σ := R₁.subsequence ∘ R₂.subsequence
  have hσ : StrictMono σ := R₁.strictMono.comp R₂.strictMono
  let R : ∀ left : Bool, KernelBoundaryReduction P.kernel words (point left) := fun left => by
    cases left
    · exact last
    · exact first
  refine ⟨Q,σ,hσ,R,?_,?_,?_,?_,fun n => tail (σ n)⟩
  · intro left
    cases left <;> rfl
  · intro left j
    cases left
    · exact hs₂ j
    · exact hs₁ j
  · intro left j
    cases left
    · exact hr₂ j
    · exact kernelBoundaryReductionAlong_regimes R₁ R₂.subsequence R₂.strictMono hr₁ j
  · exact ⟨terminalCallRoom_subsequence V.middleCall
      (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n)))
      σ hσ.tendsto_atTop room⟩

end Hilbert16.RawPackets
