import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OrdinaryBoundaryReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original-input bounded damped additive clock reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAFiniteParameterBox (M : ℝ) : Set (AdditiveAArguments S.slow.count S.ordinaryDimension) :=
  Icc C.threshold M ×ˢ (Icc 0 M ×ˢ (Icc (-C.amplitude) C.amplitude ×ˢ
    (closedBall 0 C.amplitude ×ˢ (Icc (-C.amplitude) C.amplitude ×ˢ
      closedBall S.parameterCenter C.parameterSlack))))

theorem additiveAFiniteParameterBox_compact (M : ℝ) : IsCompact (additiveAFiniteParameterBox C M) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))))

/-- Boundedness of the original outer clock bounds every old independent
argument. The working-state margin constructs the ordinary extension and
its exact call-free graph for every requested old independent derivative.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:772–789,838–871. -/
theorem additiveA_bounded_clock_source_reduction
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).2.1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨M, hM⟩ := bounded
  have inside (n : ℕ) : C.layout (sequence n) ∈ additiveAFiniteParameterBox C M := by
    have h := (C.admitted _).mp (admitted n)
    have hq : C.threshold < (C.layout (sequence n)).1 := h.1
    have hQ : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 := h.2.1
    have hMQ : (C.layout (sequence n)).2.1 ≤ M := hM (Set.mem_range_self n)
    have hqpos : 0 < (C.layout (sequence n)).1 := by linarith [C.threshold_large]
    refine ⟨⟨hq.le, by linarith⟩, ⟨by linarith, hMQ⟩, abs_le.mp h.2.2.1.le, ?_,
      abs_le.mp h.2.2.2.2.1.le, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact h.2.2.2.1.le
    · rw [mem_closedBall, dist_eq_norm]
      exact h.2.2.2.2.2.le
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := (additiveAFiniteParameterBox_compact C M).tendsto_subseq inside
  have hseq : Tendsto (fun n => sequence (σ n)) atTop (𝓝 (C.layout.symm p)) := by
    simpa only [Function.comp_def, C.layout.symm_apply_apply] using
      (C.layout.symm.continuous.tendsto p).comp hlimit
  obtain ⟨U, f, hU, hpU, hf, hid⟩ := additiveA_finite_corner_extension C working
    (fun n => sequence (σ n)) (fun n => admitted (σ n)) (C.layout.symm p) hseq
  obtain ⟨B, hcount, hsources, hregimes⟩ := ordinary_extension_boundary_reduction K words
    (fun n => sequence (σ n)) (fun n => admitted (σ n)) (C.layout.symm p) hseq U f hU hpU hf hid
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := σ ∘ B.subsequence
    strictMono := hσ.comp B.strictMono
    rewriting := B.rewriting
    admissible := B.admissible
    alternative := B.alternative }
  exact ⟨R, hcount, hsources, hregimes⟩

end Hilbert16.RawPackets
