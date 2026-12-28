import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedCompleteReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Source-backed primitive reductions after successive selections -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual primitive producer can be run after every further increasing
selection. The original selected limits supply its inputs; no previously
chosen reduction or intersection of unrelated subsequences is required.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem primitive_selected_complete_source_reduction_hereditary
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => P.model.clock i (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock i (sequence n)) atTop atTop))
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop))
    (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto
      (fun n => P.model.withoutClocks (sequence n)) atTop (𝓝 ordinaryLimit))
    (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ R : KernelBoundaryReduction P.kernel words (sequence ∘ σ),
        (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
        ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
          (kernelBoundaryGraphSequence R)) := by
  intro σ hσ
  exact primitive_selected_complete_source_reduction finiteRatio P (sequence ∘ σ)
    (fun n => admitted (σ n))
    (fun i => nonnegative_clock_limit_reindex (limits i) σ hσ)
    (nonnegative_clock_limit_reindex ratioLimit σ hσ)
    ordinaryLimit (ordinaryConverges.comp hσ.tendsto_atTop) words hzero

end Hilbert16.RawPackets
