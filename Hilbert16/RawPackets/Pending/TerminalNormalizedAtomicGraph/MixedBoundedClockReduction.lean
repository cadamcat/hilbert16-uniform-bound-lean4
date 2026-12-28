import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OrdinaryBoundaryReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original-input finite mixed clock reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- Two bounded original mixed clocks give a call-free finite reduction.
The certificate supplies compactness of all remaining independent inputs,
and its working-state margin pays for the limiting analytic ODE extension.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789,838–871. -/
theorem mixed_bounded_clock_source_reduction {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (boundedL : BddAbove (Set.range fun n => (C.layout (sequence n)).1))
    (boundedW : BddAbove (Set.range fun n => (C.layout (sequence n)).2.1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨M, hM⟩ := boundedL
  obtain ⟨N, hN⟩ := boundedW
  let box := mixedFiniteParameterBox S M N C.amplitude C.inputRadius C.parameterSlack
  have compact : IsCompact box := mixedFiniteParameterBox_compact S _ _ _ _ _
  have inside (n : ℕ) : C.layout (sequence n) ∈ box :=
    mixedFiniteParameterBox_original_mem C _ (admitted n) M N
      (hM (Set.mem_range_self n)) (hN (Set.mem_range_self n))
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := compact.tendsto_subseq inside
  have hseq : Tendsto (fun n => sequence (σ n)) atTop (𝓝 (C.layout.symm p)) := by
    simpa only [Function.comp_def, C.layout.symm_apply_apply] using
      (C.layout.symm.continuous.tendsto p).comp hlimit
  obtain ⟨U, f, hU, hpU, hf, hid⟩ := mixed_finite_corner_extension C working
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

/-- The undamped certificate bounds the exact clock ratio. A bounded
first clock therefore bounds the second clock as well.
Source: 08-mixed.tex:18–39; 10-terminal.tex:973–1029. -/
theorem mixed_undamped_second_clock_bounded {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (undamped : S.damped = false)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).1)) :
    BddAbove (Set.range fun n => (C.layout (sequence n)).2.1) := by
  obtain ⟨M, hM⟩ := bounded
  refine ⟨C.maxSlope * M, ?_⟩
  rintro y ⟨q, rfl⟩
  have h := (C.admitted _).mp (admitted q)
  have hL : 0 < (C.layout (sequence q)).1 := h.1
  have hr : (C.layout (sequence q)).2.1 / (C.layout (sequence q)).1 < C.maxSlope :=
    h.2.2.1 undamped
  have hW := (div_lt_iff₀ hL).mp hr
  have hmax : 0 ≤ C.maxSlope := by linarith [C.maxSlope_large, S.slopeLimit_nonnegative]
  exact hW.le.trans (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self q)) hmax)

/-- In the undamped mixed model only the original first-clock bound is
needed for the ordinary reduction; the original ratio guard supplies the
other bound internally. Source: 08-mixed.tex:18–39;
10-terminal.tex:973–1029; 11-counting.tex:772–789,838–871. -/
theorem mixed_undamped_bounded_length_source_reduction {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (undamped : S.damped = false)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) :=
  mixed_bounded_clock_source_reduction C working sequence admitted bounded
    (mixed_undamped_second_clock_bounded C undamped sequence admitted bounded) words

end Hilbert16.RawPackets
