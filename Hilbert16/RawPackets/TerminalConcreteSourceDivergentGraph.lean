import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.ConcreteSourceGraphAssembly
import Hilbert16.RawPackets.ConcreteSourceResidualGraph
import Hilbert16.RawPackets.Pending.JointRegularGraphPair
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.GeneratedUsedCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.JointConcreteKernelSourceReductions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.Substitution
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # One source-backed divergent graph for a finite terminal system -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Use the common original-call selection. Pull each exact independent
rewriting back through its original argument slots, join the finite graphs,
and replace the old jets in every generated residual and strict margin.
Retain the actual graph equations and original divergent coordinate; prove
local equivalence to the old zeros using graph uniqueness. -/
/-- The original terminal inputs construct one enlarged residual graph
whose actual calls retain their independent regimes and canonical sources.
No completed reduction family or graph is supplied by the terminal caller.
Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:704–778,838–871. -/
theorem terminal_forward_source_divergent_graph_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ T : DivergentTerminalGraph G sequence,
      (∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T))) ∧
      ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library := by
  classical
  obtain ⟨σ, hσ, _, coordinate, hdiverges, supply⟩ :=
    terminal_joint_kernel_forward_source_reductions_exists E G sequence hzero hcorner
  have sources : ∀ j ∈ E.usedCalls,
      ∃ R : KernelJetRewriting (E.call j).primitive.kernel
          (wordsThrough (E.call j).argumentCount (E.primitiveOrder+G.demandOrder)),
        (∀ q, (E.call j).arguments (S.original extra (sequence (σ q))) ∈ R.graph.base) ∧
        (∀ i, PrimitiveLibraryForwardPlanSources (R.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
          (fun q => Fin.append
            ((E.call j).arguments (S.original extra (sequence (σ q))))
            (R.graph.branch ((E.call j).arguments (S.original extra (sequence (σ q))))))) := by
    intro j hj
    obtain ⟨R, hsubsequence, libraries, regimes⟩ := supply j hj
    refine ⟨R.rewriting, ?_, libraries, ?_⟩
    · intro q
      have admitted := R.admissible q
      rw [hsubsequence] at admitted
      exact admitted
    · intro i
      have room := regimes i
      change Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
        (fun q => Fin.append
          ((E.call j).arguments (S.original extra (sequence (R.subsequence q))))
          (R.rewriting.graph.branch
            ((E.call j).arguments (S.original extra (sequence (R.subsequence q))))))) at room
      rw [hsubsequence] at room
      exact room
  obtain ⟨C, concrete⟩ := SourceBackedGraph.assemble_with_forward_sources (P := Hilbert16.TerminalRecords.renamedCalls extra E)
    (old := SourceBackedGraph.oldSlots (a+n+extra)) (sequence := sequence ∘ σ)
    E.usedCalls sources
  exact SourceBackedGraph.residual_graph_with_forward_sources E G sequence σ hσ coordinate hdiverges C concrete

theorem terminal_concrete_source_divergent_graph_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ T : DivergentTerminalGraph G sequence,
      (∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T))) ∧
      ∀ j, PrimitiveLibraryConcretePlanSources (T.call j).primitive.library := by
  obtain ⟨T, regimes, sources⟩ := terminal_forward_source_divergent_graph_exists E G sequence hzero hcorner
  exact ⟨T, regimes, fun j => (sources j).concretePlans⟩

#print axioms terminal_forward_source_divergent_graph_exists

end Hilbert16.RawPackets
