import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.FiniteConcreteKernelRefinement
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalCoordinateDivergence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteHereditaryReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Refine the original divergent, clock and ordinary-argument selections.
Use finite induction over usedCalls: at each step run the hereditary primitive
producer, restore the original sequence, then restrict every preceding reduction
with kernelBoundaryReductionAlong and its regime transport. -/
/-- One finite sequence of refinements synchronizes every used original
kernel reduction while preserving its literal concrete plan sources and
independent normalized regimes. Every old derivative request is fixed
before these selections.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem terminal_joint_kernel_forward_source_reductions_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ q, sequence (σ q) ∈ G.zeros) ∧
      ∃ coordinate : Fin (a+n+extra),
        Tendsto (fun q => |sequence (σ q) coordinate|) atTop atTop ∧
        ∀ j ∈ E.usedCalls,
          ∃ R : KernelBoundaryReduction (E.call j).primitive.kernel
              (wordsThrough (E.call j).argumentCount (E.primitiveOrder+G.demandOrder))
              (fun q => (E.call j).arguments (S.original extra (sequence q))),
            R.subsequence = σ ∧
            (∀ i, PrimitiveLibraryForwardPlanSources (R.rewriting.call i).primitive.library) ∧
            ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
              (kernelBoundaryGraphSequence R)) := by
  obtain ⟨τ, hτ, coordinate, hdiverges⟩ :=
    terminal_original_divergent_coordinate E G sequence hzero hcorner
  have τzero : ∀ q, (sequence ∘ τ) q ∈ G.zeros := fun q => hzero (τ q)
  obtain ⟨σ, hσ, hratios⟩ := terminal_original_call_ratio_limits E G (sequence ∘ τ) τzero
  have ratioZero : ∀ q, ((sequence ∘ τ) ∘ σ) q ∈ G.zeros := fun q => τzero (σ q)
  obtain ⟨ρ, hρ, hclocks⟩ :=
    terminal_original_call_primary_clock_limits E G ((sequence ∘ τ) ∘ σ) ratioZero
  have clockZero : ∀ q, (((sequence ∘ τ) ∘ σ) ∘ ρ) q ∈ G.zeros := fun q => ratioZero (ρ q)
  obtain ⟨κ, hκ, ordinaryLimit, ordinaryConverges⟩ :=
    terminal_original_call_nonclock_limits E G (((sequence ∘ τ) ∘ σ) ∘ ρ) clockZero
  have selectedZero : ∀ q, ((((sequence ∘ τ) ∘ σ) ∘ ρ) ∘ κ) q ∈ G.zeros :=
    fun q => clockZero (κ q)
  have selectedRatios (j : Fin E.callCount) (hj : j ∈ E.usedCalls) :=
    nonnegative_clock_limit_reindex (nonnegative_clock_limit_reindex (hratios j hj) ρ hρ) κ hκ
  have selectedClocks (j : Fin E.callCount) (hj : j ∈ E.usedCalls) (i : Fin 2) :=
    nonnegative_clock_limit_reindex (hclocks j hj i) κ hκ
  let initial := τ ∘ σ ∘ ρ ∘ κ
  have hinitial : StrictMono initial := hτ.comp (hσ.comp (hρ.comp hκ))
  have hereditary : ∀ j ∈ E.usedCalls, ∀ ν : ℕ → ℕ, StrictMono ν →
      ∃ R : KernelBoundaryReduction (E.call j).primitive.kernel
          (wordsThrough (E.call j).argumentCount (E.primitiveOrder+G.demandOrder))
          ((fun q => (E.call j).arguments (S.original extra (sequence (initial q)))) ∘ ν),
        (∀ i, PrimitiveLibraryForwardPlanSources (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R)) := by
    intro j hj
    exact primitive_selected_complete_forward_source_reduction_hereditary
      (E.call j).primitive
      (fun q => (E.call j).arguments (S.original extra (sequence (initial q))))
      (Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G _ selectedZero j hj)
      (selectedClocks j hj) (selectedRatios j hj)
      (ordinaryLimit j) (ordinaryConverges j hj)
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder+G.demandOrder))
      (terminalWordsThrough_nil _ _)
  obtain ⟨ν, hν, reductions⟩ := finite_forward_kernel_boundary_reductions_of_hereditary
    (fun j : Fin E.callCount => (E.call j).argumentCount)
    (fun j => (E.call j).primitive.kernel)
    (fun j => wordsThrough (E.call j).argumentCount (E.primitiveOrder+G.demandOrder))
    (fun j q => (E.call j).arguments (S.original extra (sequence (initial q))))
    E.usedCalls hereditary
  refine ⟨initial ∘ ν, hinitial.comp hν, fun q => hzero _, coordinate,
    (((hdiverges.comp hσ.tendsto_atTop).comp hρ.tendsto_atTop).comp
      hκ.tendsto_atTop).comp hν.tendsto_atTop, ?_⟩
  intro j hj
  obtain ⟨R, hR, libraries, regimes⟩ := reductions j hj
  refine ⟨kernelBoundaryReductionFromSubsequence
    (sequence := fun q => (E.call j).arguments (S.original extra (sequence q)))
    initial hinitial R, ?_, libraries, regimes⟩
  change initial ∘ R.subsequence = initial ∘ ν
  rw [hR]

theorem terminal_joint_kernel_concrete_source_reductions_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ q, sequence (σ q) ∈ G.zeros) ∧
      ∃ coordinate : Fin (a+n+extra),
        Tendsto (fun q => |sequence (σ q) coordinate|) atTop atTop ∧
        ∀ j ∈ E.usedCalls,
          ∃ R : KernelBoundaryReduction (E.call j).primitive.kernel
              (wordsThrough (E.call j).argumentCount (E.primitiveOrder+G.demandOrder))
              (fun q => (E.call j).arguments (S.original extra (sequence q))),
            R.subsequence = σ ∧
            (∀ i, PrimitiveLibraryConcretePlanSources (R.rewriting.call i).primitive.library) ∧
            ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
              (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, hσ, hzero', coordinate, hdiverges, reduction⟩ :=
    terminal_joint_kernel_forward_source_reductions_exists E G sequence hzero hcorner
  refine ⟨σ, hσ, hzero', coordinate, hdiverges, fun j hj => ?_⟩
  obtain ⟨R, hindex, sources, regimes⟩ := reduction j hj
  exact ⟨R, hindex, fun i => (sources i).concretePlans, regimes⟩

#print axioms terminal_joint_kernel_forward_source_reductions_exists

end Hilbert16.RawPackets
