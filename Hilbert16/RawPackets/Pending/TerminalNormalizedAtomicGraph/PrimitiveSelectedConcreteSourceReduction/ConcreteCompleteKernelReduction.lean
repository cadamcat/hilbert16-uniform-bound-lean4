import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompleteKernelBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plans on a completed kernel reduction

The completed graph stores only cohort sources. Each reduction call is
the same primitive extended by one coordinate, so a concrete plan on the
graph call is a concrete plan on the reduction call.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

theorem complete_kernel_graph_large_linear_reduction_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
      {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)
    {a d calls : ℕ} (K : ScalarKernel a)
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
    (E : Fin d → TerminalExpression P) (H : Fin a → Fin d → TerminalExpression P)
    (e : TerminalExpression P) (jet : List (Fin a) → TerminalExpression P)
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (hsrc : ∀ j, planSource (P j).primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  let clock : TerminalExpression P := terminalLinearCombination L (fun i => .coordinate (i.castAdd d))
  have hclockreg (z : Space (a + d)) : clock.RegularAt z :=
    terminalLinearCombination_regular L _ z (fun _ => trivial)
  have hclock (x : Space a) : clock.eval (Fin.append x (G.branch x)) = L x := by
    rw [terminalLinearCombination_eval]
    exact congrArg L (by funext i; exact Fin.append_left x (G.branch x) i)
  obtain ⟨F, F_E, F_H, F_jet, hFbase, hFbranch, hFamb, hFE, hFP, hFHreg, hFH,
    hFout, hFreg, hFjets, _Fsources, Fregimes⟩ :=
    terminal_output_state_graph G P E hE hP H hHreg
      (fun x hx => hH x (by rwa [← hbase])) clock (fun z _ => hclockreg z) L
      (fun x _ => hclock x) sequence (fun j => cohortSources (hsrc j)) regimes
  have hFU : F.base = U := hFbase.trans hbase
  have hproject (x : Space a) : terminalExtensionOldProjection a d 1 (Fin.append x (F.branch x)) =
      Fin.append x (G.branch x) := by
    rw [hFbranch, terminalExtensionOldProjection_append]
  let W : KernelJetRewriting K words := {
    extra := d + 1
    graph := F
    old_domain := fun x hx => hdom (hFU ▸ hx)
    callCount := calls
    call := fun j => terminalExtendCall 1 (P j)
    expression := fun word _ => terminalExtendExpression 1 (jet word)
    graph_expression := F_E
    graph_regular := fun z hz j => (hFE z hz j).1
    graph_identity := fun z hz j => (hFE z hz j).2
    calls_admitted := fun x hx j => hFP _ (F.tied x hx).1 j
    regular := fun x hx word _ =>
      (terminalExtendExpression_regular 1 (jet word) _).mpr
        ((hreg _ (hFamb _ (F.tied x hx).1)).2 word)
    identity := fun x hx word _ => by
      rw [terminalExtendExpression_eval, hproject]
      exact (hjets word x (hFU ▸ hx)).symm }
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hadmit (n : ℕ) : sequence (n + N) ∈ F.base :=
    hFU.symm ▸ hN (n + N) (by omega)
  let k : Fin (a + (d + 1)) := terminalExtensionNewEmbedding a d 1 (0 : Fin 1)
  have hk (x : Space a) : (Fin.append x (F.branch x)) k = L x := by
    have h := congrFun (terminalExtensionNewEmbedding_projection (Fin.append x (F.branch x))) (0 : Fin 1)
    refine h.trans ?_
    rw [hFbranch, terminalExtensionNewProjection_append]
    exact hclock x
  have hdiv : Tendsto (fun n =>
      |(Fin.append (sequence (n + N)) (F.branch (sequence (n + N)))) k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (large.comp (tendsto_add_atTop_nat N))).congr'
      (Eventually.of_forall fun n => congrArg abs (hk (sequence (n + N))).symm)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => n + N
    strictMono := fun i j hij => Nat.add_lt_add_right hij N
    rewriting := W
    admissible := hadmit
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  refine ⟨R, fun j => hsrc j, ?_⟩
  intro j
  obtain ⟨regime⟩ := Fregimes j
  exact ⟨terminalCallRegime_subsequence (terminalExtendCall 1 (P j))
    (fun n => Fin.append (sequence n) (F.branch (sequence n)))
    (fun n => n + N) (tendsto_add_atTop_nat N) regime⟩

theorem complete_kernel_graph_large_linear_concrete_reduction :
    type_of% (@complete_kernel_graph_large_linear_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @complete_kernel_graph_large_linear_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem complete_kernel_graph_large_linear_forward_reduction :
    type_of% (@complete_kernel_graph_large_linear_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @complete_kernel_graph_large_linear_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

end Hilbert16.RawPackets
