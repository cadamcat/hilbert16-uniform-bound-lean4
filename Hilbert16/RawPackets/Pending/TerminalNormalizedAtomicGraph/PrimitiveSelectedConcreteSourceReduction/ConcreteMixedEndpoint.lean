import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointClockBound
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointReductions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLargeClockAlternatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.BoundedConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.CallFreeConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedFiniteLength
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedIntegerReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedOrdinaryClocks
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Concrete plans on a mixed endpoint with one bounded clock

One bounded clock excludes the both-large corner. The remaining corner is
a call-free reduction, a finite length, or a finite second clock, and each
already carries a concrete plan.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixed_one_bounded_clock_forward_reduction {a : ℕ} (P : AdmittedPrimitive a)
    {S : MixedSpec} (C : MixedCertificate P.kernel S) (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (bounded : ∃ i : Fin 2, BddAbove (Set.range fun n => P.model.clock i (sequence n)))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, hσ, limit, hconv, hclocks, _⟩ :=
    primitive_admitted_clock_ordinary_subsequence P sequence admitted
  let seq := fun n => sequence (σ n)
  have hadσ : ∀ n, seq n ∈ P.kernel.domain := fun n => admitted (σ n)
  have hord : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (seq n))
      atTop (𝓝 limit) := by simpa [model] using hconv
  have hlimits : ∀ i : Fin 2, (∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n =>
        (PrimitiveCertificate.mixed S C).clock i (seq n)) atTop (𝓝 r)) ∨
      Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock i (seq n)) atTop atTop := by
    intro i
    simpa [model, PrimitiveCertificate.clock] using hclocks i
  rcases hclocks 0 with ⟨_L, _, hL⟩ | hL
  · rcases hclocks 1 with ⟨_W, _, hW⟩ | hW
    · obtain ⟨R, hcount, _, hreg⟩ := mixed_bounded_clock_concretePlan_source_reduction C working seq
        hadσ (by simpa [model, PrimitiveCertificate.clock] using hL.bddAbove_range)
        (by simpa [model, PrimitiveCertificate.clock] using hW.bddAbove_range) words
      exact ⟨kernelBoundaryReductionFromSubsequence σ hσ R,
        kernelBoundary_callFree_forwardPlanSources (R := R) hcount, hreg⟩
    · rcases mixed_selected_large_clock_alternatives C seq hadσ hlimits ⟨1, by
          simpa [model, PrimitiveCertificate.clock] using hW⟩ with hdiv | ⟨hdamp, L, _, hLfin, hWlarge⟩
      · obtain ⟨M, hM⟩ := (by simpa [model, PrimitiveCertificate.clock] using hL.bddAbove_range :
            BddAbove (Set.range fun n => (C.layout (seq n)).1))
        obtain ⟨n, hn⟩ := ((by simpa [model, PrimitiveCertificate.clock] using hdiv :
            Tendsto (fun n => (C.layout (seq n)).1) atTop atTop).eventually_gt_atTop M).exists
        exact (not_lt_of_ge (hM (Set.mem_range_self n)) hn).elim
      · obtain ⟨R, hsrc, hreg⟩ := mixed_finite_length_forward_source_reduction C seq hadσ limit
          hord hdamp L hLfin hWlarge words
        exact ⟨kernelBoundaryReductionFromSubsequence σ hσ R, hsrc, hreg⟩
  · rcases hclocks 1 with ⟨W, _, hW⟩ | hW
    · obtain ⟨R, hsrc, hreg⟩ := mixed_finite_second_clock_forward_reduction (C := C) (sequence := seq)
        working hadσ limit hord (by simpa [model, PrimitiveCertificate.clock] using hL) W
        (by simpa [model, PrimitiveCertificate.clock] using hW) words
      exact ⟨kernelBoundaryReductionFromSubsequence σ hσ R, hsrc, hreg⟩
    · obtain ⟨i, M, hM⟩ := bounded
      have hi : Tendsto (fun n => P.model.clock i (seq n)) atTop atTop := by
        fin_cases i
        · exact hL
        · exact hW
      obtain ⟨n, hn⟩ := (hi.eventually_gt_atTop M).exists
      exact (not_lt_of_ge (hM (Set.mem_range_self (σ n))) hn).elim

theorem mixed_one_bounded_clock_concrete_reduction {a : ℕ} (P : AdmittedPrimitive a)
    {S : MixedSpec} (C : MixedCertificate P.kernel S) (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (bounded : ∃ i : Fin 2, BddAbove (Set.range fun n => P.model.clock i (sequence n)))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, forward, regimes⟩ :=
    mixed_one_bounded_clock_forward_reduction P C model working sequence admitted bounded words
  exact ⟨R, fun j => (forward j).concretePlans, regimes⟩

theorem mixed_damped_endpoint_reductions_forward
    {a : ℕ} (P : AdmittedPrimitive a) {S : MixedSpec} (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    {sequence : ℕ → Space a} {limit : Space a}
    (V : MixedDampedPreparedSource C sequence limit) (endpoints : V.EndpointPullbacks)
    (words : Finset (List (Fin a))) :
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
        ∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
            (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
          mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
            V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) := by
  obtain ⟨Q, ⟨room⟩, tail⟩ := endpoints
  let point := fun (left : Bool) n =>
    mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))
  have had (left : Bool) (n : ℕ) : point left n ∈ P.kernel.domain := ((tail n).2.2.1 left).1
  have hb (left : Bool) : ∃ i : Fin 2, BddAbove (Set.range fun n => P.model.clock i (point left n)) := by
    simpa only [model] using mixed_damped_endpoint_one_bounded_clock V Q left
  obtain ⟨R₁, hs₁, hr₁⟩ := mixed_one_bounded_clock_forward_reduction P C model working
    (point true) (had true) (hb true) words
  have hb₂ : ∃ i : Fin 2, BddAbove (Set.range fun n =>
      P.model.clock i (point false (R₁.subsequence n))) := by
    obtain ⟨i, M, hM⟩ := hb false
    refine ⟨i, M, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hM (Set.mem_range_self (R₁.subsequence n))
  obtain ⟨R₂, hs₂, hr₂⟩ := mixed_one_bounded_clock_forward_reduction P C model working
    (point false ∘ R₁.subsequence) (fun n => had false (R₁.subsequence n)) hb₂ words
  let first := kernelBoundaryReductionAlong R₁ R₂.subsequence R₂.strictMono
  let last := kernelBoundaryReductionFromSubsequence R₁.subsequence R₁.strictMono R₂
  let σ := R₁.subsequence ∘ R₂.subsequence
  have hσ : StrictMono σ := R₁.strictMono.comp R₂.strictMono
  let R : ∀ left : Bool, KernelBoundaryReduction P.kernel words (point left) := fun left => by
    cases left
    · exact last
    · exact first
  refine ⟨Q, σ, hσ, R, ?_, ?_, ?_, ?_, fun n => tail (σ n)⟩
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

theorem mixed_damped_endpoint_reductions_concrete
    {a : ℕ} (P : AdmittedPrimitive a) {S : MixedSpec} (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    {sequence : ℕ → Space a} {limit : Space a}
    (V : MixedDampedPreparedSource C sequence limit) (endpoints : V.EndpointPullbacks)
    (words : Finset (List (Fin a))) :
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
        ∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
            (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
          mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
            V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) := by
  obtain ⟨Q, σ, hσ, R, aligned, forward, remainder⟩ :=
    mixed_damped_endpoint_reductions_forward P C model working V endpoints words
  exact ⟨Q, σ, hσ, R, aligned, fun left j => (forward left j).concretePlans, remainder⟩

#print axioms mixed_one_bounded_clock_forward_reduction
#print axioms mixed_damped_endpoint_reductions_forward

end Hilbert16.RawPackets
