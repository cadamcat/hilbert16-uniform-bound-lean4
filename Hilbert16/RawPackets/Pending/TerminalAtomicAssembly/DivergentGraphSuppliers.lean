import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.OrdinaryLimits
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual divergent graph anchors supply the polynomial compilation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

/-- Original zero anchors and local zero equivalence supply admission to
one polynomial graph on the actual residual domain, with all residual
values zero. No admission service is an additional hypothesis.
Source: 11-counting.tex:704–778,838–871. -/
theorem divergent_graph_polynomial_supplier
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a+n+extra)}
    (T : DivergentTerminalGraph G sequence) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ added : ℕ, ∃ A : ExpressionGraph T.call T.equation T.domain added,
      A.graph.base = T.domain ∧
      (∀ q, terminalGraphSequence T q ∈ A.graph.base) ∧
      ∀ q i, (A.value i).eval (fun j => (A.atom j).eval
        (Fin.append (terminalGraphSequence T q)
          (A.graph.branch (terminalGraphSequence T q)))) = 0 := by
  obtain ⟨added,A,base⟩ := polynomial_expression_graph_exists
    T.call T.equation T.domain T.domain_open T.regular
  have anchor (q : ℕ) : terminalGraphSequence T q ∈ T.domain ∧
      ∀ i, (T.equation i).eval (terminalGraphSequence T q) = 0 := by
    obtain ⟨U,_,inside,zero⟩ := T.zero_germ q
    apply (zero _ inside).mpr
    exact ⟨sequence (T.subsequence q), ⟨hzero _,T.admissible q⟩,rfl⟩
  have admitted (q : ℕ) : terminalGraphSequence T q ∈ A.graph.base := by
    rw [base]
    exact (anchor q).1
  refine ⟨added,A,base,admitted,?_⟩
  intro q i
  rw [A.value_identity _ (admitted q)]
  exact (anchor q).2 i

/-- The actual finite polynomial graph supplies one strict ordinary-atom
selection, keeping the old residual zeros on that same selected graph.
Source: 10-terminal.tex:973–1029; 11-counting.tex:768–789,838–871. -/
theorem divergent_graph_selected_polynomial_supplier
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a+n+extra)}
    (T : DivergentTerminalGraph G sequence) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ added : ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ B : ExpressionGraph T.call T.equation T.domain added,
        (∀ q, terminalGraphSequence T (σ q) ∈ B.graph.base) ∧
        B.OrdinaryLimits (terminalGraphSequence T ∘ σ) ∧
        ∀ q i, (B.value i).eval (fun j => (B.atom j).eval
          (Fin.append (terminalGraphSequence T (σ q))
            (B.graph.branch (terminalGraphSequence T (σ q))))) = 0 := by
  obtain ⟨added,A,_,admitted,_⟩ := divergent_graph_polynomial_supplier T hzero
  obtain ⟨σ,hσ,B,_,_,selected,limits⟩ :=
    ordinary_atom_limits_exists A (terminalGraphSequence T) admitted
  have zero (q : ℕ) : ∀ i, (T.equation i).eval (terminalGraphSequence T q) = 0 := by
    obtain ⟨U,_,inside,equivalence⟩ := T.zero_germ q
    have h := (equivalence _ inside).mpr
      ⟨sequence (T.subsequence q), ⟨hzero _,T.admissible q⟩,rfl⟩
    exact h.2
  refine ⟨added,σ,hσ,B,selected,limits,?_⟩
  intro q i
  rw [B.value_identity _ (selected q)]
  exact zero (σ q) i

end Hilbert16.RawPackets.TerminalAtomicAssembly
