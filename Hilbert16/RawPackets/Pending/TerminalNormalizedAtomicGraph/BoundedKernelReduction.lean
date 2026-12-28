import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedCallElimination
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Exact call-free rewriting of a bounded kernel corner -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual enlarged argument sequence of an independent kernel reduction. -/
def kernelBoundaryGraphSequence {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {sequence : ℕ → Space a}
    (R : KernelBoundaryReduction K words sequence) :
    ℕ → Space (a + R.rewriting.extra) :=
  fun q => Fin.append (sequence (R.subsequence q))
    (R.rewriting.graph.branch (sequence (R.subsequence q)))

/-- A bounded independent corner has an exact finite rewriting with no
primitive calls. Replace its jets by their ordinary analytic extensions and
retain the open old and new regular restrictions. One finite prefix suffices
for the whole finite old-jet request and every graph equation.
Source: 10-terminal.tex:890–945,948–1029; 11-counting.tex:724–836. -/
theorem bounded_kernel_boundary_reduction_call_free {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {sequence : ℕ → Space a}
    (R : KernelBoundaryReduction K words sequence)
    (C : BoundedKernelCorner R.rewriting (kernelBoundaryGraphSequence R)) :
    ∃ B : KernelBoundaryReduction K words sequence,
      B.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  classical
  let W := R.rewriting
  obtain ⟨op, hcenter, hrewrite⟩ := boundedKernelCorner_without_primitive_calls C
  let erase := terminalWithoutPrimitiveCalls op
  let graphRoom : Set (Space (a + W.extra)) :=
    ⋂ j, {z | (erase (W.graph_expression j)).RegularAt z}
  let requestRoom : Set (Space (a + W.extra)) :=
    ⋂ w : ↥words, {z | (erase (W.expression w.val w.property)).RegularAt z}
  let room := W.graph.ambient ∩ (graphRoom ∩ requestRoom)
  have hroom : IsOpen room := W.graph.ambient_open.inter
    ((isOpen_iInter_of_finite fun j => terminalExpression_regular_open _).inter
      (isOpen_iInter_of_finite fun w : ↥words => terminalExpression_regular_open _))
  let lift : Space a → Space (a + W.extra) := fun x => Fin.append x (W.graph.branch x)
  have hlift : ContinuousOn lift W.graph.base := by
    apply continuousOn_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [lift] using (continuous_apply j : Continuous (fun x : Space a => x j)).continuousOn
    · simpa [lift] using (continuousOn_pi.mp W.graph.branch_analytic.continuousOn) j
  have hgraph : ∀ᶠ q in atTop, ∀ j,
      (erase (W.graph_expression j)).RegularAt (kernelBoundaryGraphSequence R q) := by
    apply eventually_all.mpr
    intro j
    apply (hrewrite (W.graph_expression j)).2
    intro q
    exact W.graph_regular _ (W.graph.tied _ (R.admissible q)).1 j
  have hrequest : ∀ᶠ q in atTop, ∀ w : ↥words,
      (erase (W.expression w.val w.property)).RegularAt (kernelBoundaryGraphSequence R q) := by
    apply eventually_all.mpr
    intro w
    apply (hrewrite (W.expression w.val w.property)).2
    intro q
    exact W.regular _ (R.admissible q) w.val w.property
  have htail : ∀ᶠ q in atTop, kernelBoundaryGraphSequence R q ∈ room := by
    filter_upwards [hgraph, hrequest] with q hg hw
    exact ⟨(W.graph.tied _ (R.admissible q)).1,
      Set.mem_iInter.mpr hg, Set.mem_iInter.mpr hw⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let graph : RegularGraph a W.extra := {
    base := W.graph.base ∩ lift ⁻¹' room
    base_open := hlift.isOpen_inter_preimage W.graph.base_open hroom
    branch := W.graph.branch
    branch_analytic := W.graph.branch_analytic.mono fun _ hx => hx.1
    equation := W.graph.equation
    ambient := room
    ambient_open := hroom
    equation_analytic := W.graph.equation_analytic.mono fun _ hx => hx.1
    tied := fun x hx => ⟨hx.2, (W.graph.tied x hx.1).2⟩
    regular := fun x hx => W.graph.regular x hx.1
    unique := fun x hx y hy hzero => W.graph.unique x hx.1 y hy.1 hzero }
  let rewriting : KernelJetRewriting K words := {
    extra := W.extra
    graph := graph
    old_domain := fun x hx => W.old_domain hx.1
    callCount := 0
    call := Fin.elim0
    expression := fun word hw => erase (W.expression word hw)
    graph_expression := fun j => erase (W.graph_expression j)
    graph_regular := fun z hz j => Set.mem_iInter.mp hz.2.1 j
    graph_identity := fun z hz j => by
      rw [(hrewrite (W.graph_expression j)).1 z (W.graph_regular z hz.1 j)
        (Set.mem_iInter.mp hz.2.1 j)]
      exact W.graph_identity z hz.1 j
    calls_admitted := fun _ _ j => Fin.elim0 j
    regular := fun x hx word hw => Set.mem_iInter.mp hx.2.2.2 ⟨word, hw⟩
    identity := fun x hx word hw => by
      exact (W.identity x hx.1 word hw).trans
        ((hrewrite (W.expression word hw)).1 _ (W.regular x hx.1 word hw)
          (Set.mem_iInter.mp hx.2.2.2 ⟨word, hw⟩)).symm }
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := fun q => R.subsequence (q + N)
    strictMono := fun i j hij => R.strictMono (Nat.add_lt_add_right hij N)
    rewriting := rewriting
    admissible := fun q => ⟨R.admissible (q + N), hN (q + N) (Nat.le_add_left N q)⟩
    alternative := Or.inl ⟨{
      limit := C.limit
      converges := C.converges.comp (tendsto_add_atTop_nat N)
      graph_analytic := C.graph_analytic
      primitive_extension := fun j => Fin.elim0 j }⟩ }
  exact ⟨B, rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩

end Hilbert16.RawPackets
