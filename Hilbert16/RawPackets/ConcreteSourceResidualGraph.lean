import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.ExpressionRegularity
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.ConcreteSourceGraphAssembly
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.GeneratedExpressions
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.GeneratedUsedCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.Substitution
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Exact generated zero sets on simultaneous independent jet graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.SourceBackedGraph
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords
open Hilbert16.RawPackets.TerminalAtomicAssembly
open scoped Topology

private theorem positive_regular_open {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) : IsOpen {z | e.RegularAt z ∧ 0 < e.eval z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hr, hc⟩ := terminalExpression_regular_neighborhood e z hz.1
  exact hr.and (hc (isOpen_Ioi.mem_nhds hz.2))

/-- Exact finite independent jet replacements give the full generated zero
set on the retained graph, with every strict margin still present.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–778,838–871. -/
private theorem residual_graph_with_library_sources
    (source : ∀ {arity : ℕ} {K : ScalarKernel arity} {model : PrimitiveCertificate K},
      RetestablePrimitiveLibrary model → Prop)
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (coordinate : Fin (a+n+extra))
    (diverges : Tendsto (fun q => |sequence (σ q) coordinate|) atTop atTop)
    (C : Assembly (N := E.primitiveOrder+G.demandOrder) (renamedCalls extra E)
      (oldSlots (a+n+extra)) (sequence ∘ σ) E.usedCalls)
    (concrete : ∀ j, source (C.call j).primitive.library) :
    ∃ T : DivergentTerminalGraph G sequence,
      (∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T))) ∧
      ∀ j, source (T.call j).primitive.library := by
  let D := a+n+extra
  let embed := (oldSlots D).trans (Fin.castAddEmb C.added)
  let expression := fun i => substitute embed C.jet (generatedExpressions E G i)
  let eq := fun i : Fin (m+G.equations.length) => expression
    (Fin.castAdd (S.marginCount+G.margins.length) i)
  let margin := fun i : Fin (S.marginCount+G.margins.length) => expression
    (Fin.natAdd (m+G.equations.length) i)
  have correct (x : Space D) (hx : x ∈ C.graph.base) (hd : x ∈ G.domain) (i) :
      (expression i).RegularAt (Fin.append x (C.graph.branch x)) ∧
      (expression i).eval (Fin.append x (C.graph.branch x)) =
        (generatedExpressions E G i).eval (Fin.append x 0) := by
    have jets := C.jet_correct x hx
    have hinput : (fun i => Fin.append x (C.graph.branch x) (embed i)) =
        (fun i => x (oldSlots D i)) := by
      ext i
      exact Fin.append_left x (C.graph.branch x) (oldSlots D i)
    have baseeq : (fun i => x (oldSlots D i)) = Fin.append x (0 : Space 0) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
      rw [Fin.append_left]
      rfl
    have hjets : ∀ j ∈ E.usedCalls, ∀ word, word.length ≤ E.primitiveOrder+G.demandOrder →
        (C.jet j word).RegularAt (Fin.append x (C.graph.branch x)) ∧
        (C.jet j word).eval (Fin.append x (C.graph.branch x)) =
          independentJet word (renamedCalls extra E j).primitive.kernel.transfer
            ((renamedCalls extra E j).arguments
              (fun i => Fin.append x (C.graph.branch x) (embed i))) := by
      intro j hj word hw
      rw [hinput]
      exact jets j hj word hw
    have result := substitute_correct embed C.jet E.usedCalls
      (Fin.append x (C.graph.branch x)) hjets (generatedExpressions E G i)
      (generated_expressions_used_calls_subset E G i)
      (generated_expressions_order_le E G i) (by
        rw [hinput, baseeq]
        exact generated_expressions_regular E G (Fin.append x 0)
          (by simpa only [projAppendCombined] using hd) i)
    rw [hinput, baseeq] at result
    exact result
  have eq_correct (x : Space D) (hx : x ∈ C.graph.base) (hd : x ∈ G.domain) (i) :
      (eq i).RegularAt (Fin.append x (C.graph.branch x)) ∧
      (eq i).eval (Fin.append x (C.graph.branch x)) = (sourceEquation G i).eval x := by
    obtain ⟨hr, he⟩ := correct x hx hd (Fin.castAdd (S.marginCount+G.margins.length) i)
    refine ⟨hr, he.trans ?_⟩
    simp only [generatedExpressions, Fin.addCases_left]
    have h := (compileGenerated_forward E G (sourceEquation G i) (Fin.append x 0)
      (by simpa only [projAppendCombined] using hd)
      (by simpa only [projAppendCombined] using source_equation_regular G x hd i)).1
    simpa only [projAppendCombined] using h
  have margin_correct (x : Space D) (hx : x ∈ C.graph.base) (hd : x ∈ G.domain) (i) :
      (margin i).RegularAt (Fin.append x (C.graph.branch x)) ∧
      0 < (margin i).eval (Fin.append x (C.graph.branch x)) := by
    obtain ⟨hr, he⟩ := correct x hx hd (Fin.natAdd (m+G.equations.length) i)
    refine ⟨hr, ?_⟩
    rw [he]
    simp only [generatedExpressions, Fin.addCases_right]
    have h := (compileGenerated_forward E G (sourceMargin G i) (Fin.append x 0)
      (by simpa only [projAppendCombined] using hd)
      (by simpa only [projAppendCombined] using (source_margin_regular_positive G x hd i).1)).1
    rw [projAppendCombined] at h
    rw [h]
    exact (source_margin_regular_positive G x hd i).2
  let domain : Set (Space (D+C.added)) :=
    (firstBlockCLM D C.added ⁻¹' (G.domain ∩ C.graph.base)) ∩ C.graph.ambient ∩
      {z | ∀ i, (eq i).RegularAt z} ∩ {z | ∀ i, (margin i).RegularAt z ∧ 0 < (margin i).eval z}
  have domain_open : IsOpen domain := by
    apply IsOpen.inter
    · apply IsOpen.inter
      · exact ((G.isOpen_domain.inter C.graph.base_open).preimage
          (firstBlockCLM D C.added).continuous).inter C.graph.ambient_open
      · simpa only [Set.setOf_forall] using
          isOpen_iInter_of_finite (fun i => terminalExpression_regular_open (eq i))
    · simpa only [Set.setOf_forall] using
        isOpen_iInter_of_finite (fun i => positive_regular_open (margin i))
  have domain_branch (x : Space D) (hx : x ∈ C.graph.base) (hd : x ∈ G.domain) :
      Fin.append x (C.graph.branch x) ∈ domain := by
    refine ⟨⟨⟨?_, (C.graph.tied x hx).1⟩, fun i => (eq_correct x hx hd i).1⟩,
      margin_correct x hx hd⟩
    change firstBlockCLM D C.added (Fin.append x (C.graph.branch x)) ∈ G.domain ∩ C.graph.base
    rw [terminal_firstBlock_append]
    exact ⟨hd, hx⟩
  let equations := Fin.append C.equation eq
  have zero_equiv (z : Space (D+C.added)) :
      (z ∈ domain ∧ ∀ j, (equations j).eval z = 0) ↔
        z ∈ (fun x => Fin.append x (C.graph.branch x)) '' (G.zeros ∩ C.graph.base) := by
    constructor
    · rintro ⟨hd, hz⟩
      let x := firstBlockCLM D C.added z
      let y := lastBlockCLM D C.added z
      have hxy : Fin.append x y = z := terminal_append_blocks z
      have hbase : x ∈ C.graph.base := hd.1.1.1.2
      have horiginal : x ∈ G.domain := hd.1.1.1.1
      have hgraph : C.graph.equation z = 0 := by
        ext i
        have hi := hz (Fin.castAdd (m+G.equations.length) i)
        simp only [equations, Fin.append_left] at hi
        rw [(C.finite_equation z hd.1.1.2 i).2] at hi
        exact hi
      have hy : y = C.graph.branch x := C.graph.unique x hbase y
        (by rw [hxy]; exact hd.1.1.2) (by rw [hxy]; exact hgraph)
      have hzbranch : z = Fin.append x (C.graph.branch x) := by rw [← hxy, hy]
      refine ⟨x, ⟨(source_equations_zero_iff G x).mp ⟨horiginal, ?_⟩, hbase⟩, hzbranch.symm⟩
      intro i
      have hi := hz (Fin.natAdd C.added i)
      simp only [equations, Fin.append_right] at hi
      rw [hzbranch, (eq_correct x hbase horiginal i).2] at hi
      exact hi
    · rintro ⟨x, ⟨hxzero, hxbase⟩, rfl⟩
      refine ⟨domain_branch x hxbase hxzero.1, ?_⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_)
      · simp only [equations, Fin.append_left]
        rw [(C.finite_equation _ (C.graph.tied x hxbase).1 j).2,
          (C.graph.tied x hxbase).2]
        rfl
      · simp only [equations, Fin.append_right]
        rw [(eq_correct x hxbase hxzero.1 j).2]
        exact ((source_equations_zero_iff G x).mpr hxzero).2 j
  refine ⟨{
    added := C.added
    graph := C.graph
    subsequence := σ
    strictMono := hσ
    admissible := C.admitted
    callCount := C.callCount
    call := C.call
    equationCount := C.added + (m+G.equations.length)
    equation := equations
    domain := domain
    domain_open := domain_open
    regular := ?_
    retains := fun z hz => hz.1.1.1.1
    zero_germ := fun q => ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun z _ => zero_equiv z⟩
    coordinate := Fin.castAdd C.added coordinate
    diverges := ?_ }, C.regimes, concrete⟩
  · intro z hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simp only [equations, Fin.append_left]
      exact (C.finite_equation z hz.1.1.2 j).1
    · simp only [equations, Fin.append_right]
      exact hz.1.2 j
  · simpa only [Fin.append_left] using diverges

theorem residual_graph_with_concrete_sources {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (coordinate : Fin (a+n+extra))
    (diverges : Tendsto (fun q => |sequence (σ q) coordinate|) atTop atTop)
    (C : Assembly (N := E.primitiveOrder+G.demandOrder) (renamedCalls extra E)
      (oldSlots (a+n+extra)) (sequence ∘ σ) E.usedCalls)
    (concrete : ∀ j, PrimitiveLibraryConcretePlanSources (C.call j).primitive.library) :
    ∃ T : DivergentTerminalGraph G sequence,
      (∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T))) ∧
      ∀ j, PrimitiveLibraryConcretePlanSources (T.call j).primitive.library :=
  residual_graph_with_library_sources (fun L => PrimitiveLibraryConcretePlanSources L)
    E G sequence σ hσ coordinate diverges C concrete

/-- The generated zero graph retains forward sources on the same assembled calls. -/
theorem residual_graph_with_forward_sources {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (coordinate : Fin (a+n+extra))
    (diverges : Tendsto (fun q => |sequence (σ q) coordinate|) atTop atTop)
    (C : Assembly (N := E.primitiveOrder+G.demandOrder) (renamedCalls extra E)
      (oldSlots (a+n+extra)) (sequence ∘ σ) E.usedCalls)
    (concrete : ∀ j, PrimitiveLibraryForwardPlanSources (C.call j).primitive.library) :
    ∃ T : DivergentTerminalGraph G sequence,
      (∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T))) ∧
      ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library :=
  residual_graph_with_library_sources (fun L => PrimitiveLibraryForwardPlanSources L)
    E G sequence σ hσ coordinate diverges C concrete

#print axioms residual_graph_with_forward_sources

end Hilbert16.RawPackets.SourceBackedGraph
