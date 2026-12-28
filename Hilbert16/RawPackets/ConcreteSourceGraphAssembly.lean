import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyStep
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Concrete source provenance through simultaneous graph assembly -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.SourceBackedGraph
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords
open scoped Topology

variable {B D count N : ℕ} {P : Fin count → PrimitiveCall B}
  {old : Fin B ↪ Fin D} {sequence : ℕ → Space D}

/-- Retain the concrete provenance of the very libraries selected by the
finite implicit graph assembly. The entire existing graph, original jet
identities and call regimes remain in the same assembled object.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
private theorem assemble_with_library_sources
    (source : ∀ {arity : ℕ} {K : ScalarKernel arity} {model : PrimitiveCertificate K},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K : ScalarKernel arity} {model : PrimitiveCertificate K}
      {L : RetestablePrimitiveLibrary model}, source L → PrimitiveLibraryChartCohortSources L)
    (used : Finset (Fin count))
    (supply : ∀ j ∈ used,
      ∃ R : KernelJetRewriting (P j).primitive.kernel (wordsThrough (P j).argumentCount N),
        (∀ q, (P j).arguments (fun i => sequence q (old i)) ∈ R.graph.base) ∧
        (∀ i, source (R.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
          (fun q => Fin.append ((P j).arguments (fun i => sequence q (old i)))
            (R.graph.branch ((P j).arguments (fun i => sequence q (old i))))))) :
    ∃ C : Assembly (N := N) P old sequence used,
      ∀ i, source (C.call i).primitive.library := by
  classical
  induction used using Finset.induction_on with
  | empty => exact ⟨empty P old sequence, fun i => Fin.elim0 i⟩
  | @insert j rest hj ih =>
    obtain ⟨C, concrete⟩ := ih (fun k hk => supply k (Finset.mem_insert_of_mem hk))
    obtain ⟨R, admitted, sources, regimes⟩ := supply j (Finset.mem_insert_self _ _)
    refine ⟨extend C j R admitted (fun i => cohortSources (sources i)) regimes, ?_⟩
    intro i
    change source
      (terminalImplicitCallFamily C.call R.call (slots P old sequence C j) i).primitive.library
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [terminalImplicitCallFamily_old]
      exact concrete k
    · rw [terminalImplicitCallFamily_inner]
      exact sources k

theorem assemble_with_concrete_sources (used : Finset (Fin count))
    (supply : ∀ j ∈ used,
      ∃ R : KernelJetRewriting (P j).primitive.kernel (wordsThrough (P j).argumentCount N),
        (∀ q, (P j).arguments (fun i => sequence q (old i)) ∈ R.graph.base) ∧
        (∀ i, PrimitiveLibraryConcretePlanSources (R.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
          (fun q => Fin.append ((P j).arguments (fun i => sequence q (old i)))
            (R.graph.branch ((P j).arguments (fun i => sequence q (old i))))))) :
    ∃ C : Assembly (N := N) P old sequence used,
      ∀ i, PrimitiveLibraryConcretePlanSources (C.call i).primitive.library :=
  assemble_with_library_sources (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)
    used supply

/-- The finite graph retains forward sources on its exact implicit call family. -/
theorem assemble_with_forward_sources (used : Finset (Fin count))
    (supply : ∀ j ∈ used,
      ∃ R : KernelJetRewriting (P j).primitive.kernel (wordsThrough (P j).argumentCount N),
        (∀ q, (P j).arguments (fun i => sequence q (old i)) ∈ R.graph.base) ∧
        (∀ i, PrimitiveLibraryForwardPlanSources (R.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
          (fun q => Fin.append ((P j).arguments (fun i => sequence q (old i)))
            (R.graph.branch ((P j).arguments (fun i => sequence q (old i))))))) :
    ∃ C : Assembly (N := N) P old sequence used,
      ∀ i, PrimitiveLibraryForwardPlanSources (C.call i).primitive.library :=
  assemble_with_library_sources (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)
    used supply

#print axioms assemble_with_forward_sources

end Hilbert16.RawPackets.SourceBackedGraph
