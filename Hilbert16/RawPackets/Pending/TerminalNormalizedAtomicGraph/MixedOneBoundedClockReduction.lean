import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedAdditiveACompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundedWReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFastCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFiniteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedWholeMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedOrdinaryClocks
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Complete mixed reductions when one actual primary clock is bounded -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- One bounded actual mixed clock excludes the only remaining mixed
alternative after the completed finite-length and bounded-second-clock
reductions. All limits and the ordinary center are selected internally.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_one_bounded_clock_source_reduction
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) {S : MixedSpec} (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (bounded : ∃ i : Fin 2, BddAbove (Set.range fun n => P.model.clock i (sequence n)))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ,hσ,limit,hconv,hclocks,hratio⟩ := primitive_admitted_clock_ordinary_subsequence P sequence admitted
  rcases primitive_selected_mixed_bounded_W_reduction_alternative finiteRatio P (sequence ∘ σ)
    (fun n => admitted (σ n)) hclocks hratio limit hconv words with ⟨R,hsources,hregimes⟩ | ⟨remaining,_⟩
  · exact ⟨kernelBoundaryReductionFromSubsequence σ hσ R,hsources,hregimes⟩
  · obtain ⟨i,M,hM⟩ := bounded
    have hlarge0 : Tendsto (fun n => P.model.clock 0 (sequence (σ n))) atTop atTop := by
      have h := remaining.1.2
      simp only [model] at h
      rw [model]
      exact h
    have hlarge1 : Tendsto (fun n => P.model.clock 1 (sequence (σ n))) atTop atTop := by
      have h := remaining.2
      simp only [model] at h
      rw [model]
      exact h
    have hi : Tendsto (fun n => P.model.clock i (sequence (σ n))) atTop atTop := by
      fin_cases i
      · exact hlarge0
      · exact hlarge1
    obtain ⟨n,hn⟩ := (hi.eventually_gt_atTop M).exists
    exact (not_lt_of_ge (hM (Set.mem_range_self (σ n))) hn).elim

end Hilbert16.RawPackets
