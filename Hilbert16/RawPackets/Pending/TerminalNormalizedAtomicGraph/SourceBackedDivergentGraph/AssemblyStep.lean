import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Adjoining one independent kernel rewriting to a finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.SourceBackedGraph
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords
open scoped Topology

variable {B D count N : ℕ} {P : Fin count → PrimitiveCall B}
  {old : Fin B ↪ Fin D} {sequence : ℕ → Space D} {done : Finset (Fin count)}

/-- Adjoin one exact rewriting through its original independent slots.
The old equations and new equations are both retained on the pullback.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def extend (C : Assembly (N := N) P old sequence done) (j : Fin count)
    (R : KernelJetRewriting (P j).primitive.kernel (wordsThrough (P j).argumentCount N))
    (admitted : ∀ q, (P j).arguments (fun i => sequence q (old i)) ∈ R.graph.base)
    (sources : ∀ i, PrimitiveLibraryChartCohortSources (R.call i).primitive.library)
    (regimes : ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
      (fun q => Fin.append ((P j).arguments (fun i => sequence q (old i)))
        (R.graph.branch ((P j).arguments (fun i => sequence q (old i))))))) :
    Assembly (N := N) P old sequence (insert j done) := by
  classical
  let ι := slots P old sequence C j
  let A := terminalSlotProjection ι
  let H := terminalImplicitGraphPullback C.graph R.graph A
  let Q := terminalImplicitCallFamily C.call R.call ι
  have arg (x : Space D) : terminalGraphArguments C.graph A x =
      (P j).arguments (fun i => x (old i)) := slots_arguments P old sequence C j x
  let jet (k : Fin count) (word : List (Fin (P k).argumentCount)) : TerminalExpression Q :=
    if h : k = j then by
      subst k
      exact if hw : word ∈ wordsThrough (P j).argumentCount N then
        terminalImplicitInnerExpression C.call ι (R.expression word hw)
      else .constant 0
    else terminalImplicitOldExpression R.call ι (C.jet k word)
  refine {
    added := C.added + R.extra
    graph := H
    admitted := fun q => ⟨C.admitted q, by
      change terminalGraphArguments C.graph A (sequence q) ∈ R.graph.base
      rw [arg]
      exact admitted q⟩
    callCount := C.callCount + R.callCount
    call := Q
    sources := terminalImplicitCallFamily_sources C.call R.call ι C.sources sources
    regimes := ?_
    equation := terminalImplicitEquationExpressions ι C.equation R.graph_expression
    finite_equation := ?_
    jet := jet
    jet_correct := ?_ }
  · apply terminalImplicitCallFamily_regimes C.graph R.graph C.call R.call ι sequence C.regimes
    change ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
      (fun q => Fin.append (terminalGraphArguments C.graph A (sequence q))
        (R.graph.branch (terminalGraphArguments C.graph A (sequence q)))))
    simpa only [arg] using regimes
  · intro z hz
    exact terminalImplicitEquationExpressions_finite C.graph R.graph ι C.equation
      R.graph_expression C.finite_equation
      (fun z hz i => ⟨R.graph_regular z hz i, R.graph_identity z hz i⟩) hz
  · intro x hx k hk word hw
    have hold := terminalImplicitGraphPullback_old C.graph R.graph A x
    have hinner := terminalImplicitGraphPullback_inner C.graph R.graph A x
    change x ∈ C.graph.base ∧ terminalGraphArguments C.graph A x ∈ R.graph.base at hx
    rcases Finset.mem_insert.mp hk with hkj | hk
    · subst k
      have hword := word_mem word hw
      have hb : (P j).arguments (fun i => x (old i)) ∈ R.graph.base := by
        simpa only [arg] using hx.2
      dsimp only [jet]
      simp only [dite_true, hword]
      rw [terminalImplicitInnerExpression_regular, terminalImplicitInnerExpression_eval,
        hinner, arg]
      exact ⟨R.regular _ hb word hword, (R.identity _ hb word hword).symm⟩
    · by_cases hkj : k = j
      · subst k
        have hword := word_mem word hw
        have hb : (P j).arguments (fun i => x (old i)) ∈ R.graph.base := by
          simpa only [arg] using hx.2
        dsimp only [jet]
        simp only [dite_true, hword]
        rw [terminalImplicitInnerExpression_regular, terminalImplicitInnerExpression_eval,
          hinner, arg]
        exact ⟨R.regular _ hb word hword, (R.identity _ hb word hword).symm⟩
      · dsimp only [jet]
        rw [dif_neg hkj, terminalImplicitOldExpression_regular,
          terminalImplicitOldExpression_eval, hold]
        exact C.jet_correct x hx.1 k hk word hw

/-- Finitely many original independent rewritings combine without another
subsequence selection or any common radius assumption.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem assemble (used : Finset (Fin count))
    (supply : ∀ j ∈ used,
      ∃ R : KernelJetRewriting (P j).primitive.kernel (wordsThrough (P j).argumentCount N),
        (∀ q, (P j).arguments (fun i => sequence q (old i)) ∈ R.graph.base) ∧
        (∀ i, PrimitiveLibraryChartCohortSources (R.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.call i)
          (fun q => Fin.append ((P j).arguments (fun i => sequence q (old i)))
            (R.graph.branch ((P j).arguments (fun i => sequence q (old i))))))) :
    Nonempty (Assembly (N := N) P old sequence used) := by
  classical
  induction used using Finset.induction_on with
  | empty => exact ⟨empty P old sequence⟩
  | @insert j rest hj ih =>
    obtain ⟨C⟩ := ih (fun k hk => supply k (Finset.mem_insert_of_mem hk))
    obtain ⟨R, admitted, sources, regimes⟩ := supply j (Finset.mem_insert_self _ _)
    exact ⟨extend C j R admitted sources regimes⟩

end Hilbert16.RawPackets.SourceBackedGraph
