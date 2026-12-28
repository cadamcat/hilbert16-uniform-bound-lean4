import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OrdinaryBoundaryReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original-input finite layer clock reductions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- A bounded original layer clock gives a call-free finite reduction.
The certificate supplies compactness of all remaining independent inputs,
and its working-state margin pays for the limiting analytic ODE extension.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789,838–871. -/
theorem layer_bounded_clock_source_reduction {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨M, hM⟩ := bounded
  let box := layerFiniteParameterBox S M C.amplitude C.inputRadius C.parameterSlack
  have compact : IsCompact box := layerFiniteParameterBox_compact S _ _ _ _
  have inside (n : ℕ) : C.layout (sequence n) ∈ box := by
    have hn := (C.admitted _).mp (admitted n)
    refine ⟨⟨C.threshold_positive.le.trans hn.1.le, hM (Set.mem_range_self n)⟩, ?_, ?_, ?_, ?_⟩
    · simpa [mem_closedBall, dist_zero_right] using hn.2.1.le
    · simpa [mem_closedBall, dist_zero_right] using hn.2.2.1.le
    · simpa [mem_closedBall, Real.dist_eq] using hn.2.2.2.1.le
    · simpa [mem_closedBall, dist_eq_norm] using hn.2.2.2.2.le
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := compact.tendsto_subseq inside
  have hseq : Tendsto (fun n => sequence (σ n)) atTop (𝓝 (C.layout.symm p)) := by
    simpa only [Function.comp_def, C.layout.symm_apply_apply] using
      (C.layout.symm.continuous.tendsto p).comp hlimit
  obtain ⟨U, f, hU, hpU, hf, hid⟩ := layer_finite_corner_extension C working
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
