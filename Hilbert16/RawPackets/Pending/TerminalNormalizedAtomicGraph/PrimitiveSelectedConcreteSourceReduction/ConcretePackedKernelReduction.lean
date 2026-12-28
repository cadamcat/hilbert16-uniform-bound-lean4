import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCompleteKernelReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Kernel reductions for the two packed call families

The finite packed family is one extension of the middle call appended to
the earlier calls. The large packed family is that append of the last
residual call. Each reduction uses the concrete plan of that family.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

def finitePackedCalls {a d0 b calls : ℕ}
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b) :
    Fin (calls + 1) → PrimitiveCall (a + ((d0 + b) + 1)) :=
  fun j => terminalExtendCall 1 (terminalAppendedCallFamily earlier source j)

def largePackedCalls {a d0 b calls : ℕ}
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b) :
    Fin (calls + 1) → PrimitiveCall (a + (d0 + b)) :=
  terminalAppendedCallFamily earlier source

theorem finitePackedCalls_eq {a d0 b calls : ℕ}
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b) :
    finitePackedCalls earlier source =
      fun j => terminalExtendCall 1 (terminalAppendedCallFamily earlier source j) := rfl

theorem largePackedCalls_eq {a d0 b calls : ℕ}
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b) :
    largePackedCalls earlier source = terminalAppendedCallFamily earlier source := rfl

theorem finite_branch_reduction_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
      {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)
    {a d0 b calls : ℕ} (K : ScalarKernel a)
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b)
    (hold : ∀ j, planSource (earlier j).primitive.library)
    (hnew : planSource source.primitive.library)
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a ((d0 + b) + 1))
    (E : Fin ((d0 + b) + 1) → TerminalExpression (finitePackedCalls earlier source))
    (H : Fin a → Fin ((d0 + b) + 1) → TerminalExpression (finitePackedCalls earlier source))
    (e : TerminalExpression (finitePackedCalls earlier source))
    (jet : List (Fin a) → TerminalExpression (finitePackedCalls earlier source))
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((finitePackedCalls earlier source) j).arguments z ∈
        ((finitePackedCalls earlier source) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls earlier source j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) :=
  complete_kernel_graph_large_linear_reduction_with_sources planSource cohortSources K U hdom sequence htail G
    (finitePackedCalls earlier source) E H e jet hbase hE hAdmit hHreg hH hreg hvalue hjets
    (terminalAppendedCallFamily_librarySources planSource earlier source hold hnew) regimes L large words


theorem finite_branch_concrete_reduction :
    type_of% (@finite_branch_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @finite_branch_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem finite_branch_forward_reduction :
    type_of% (@finite_branch_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @finite_branch_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

/-- A finite first endpoint has no earlier call, so its packed plan is the
middle call extended once. -/
theorem finite_first_reduction_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
      {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)
    {a d0 : ℕ} {S : AdditiveASpec} (K : ScalarKernel a)
    (Q : AdditiveAMiddleSource S) (hQ : planSource Q.library)
    (earlier : Fin 0 → PrimitiveCall (a + d0))
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a ((d0 + Q.call.argumentCount) + 1))
    (E : Fin ((d0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls earlier Q.call))
    (H : Fin a → Fin ((d0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls earlier Q.call))
    (e : TerminalExpression (finitePackedCalls earlier Q.call))
    (jet : List (Fin a) → TerminalExpression (finitePackedCalls earlier Q.call))
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((finitePackedCalls earlier Q.call) j).arguments z ∈
        ((finitePackedCalls earlier Q.call) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls earlier Q.call j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) :=
  finite_branch_reduction_with_sources planSource cohortSources K earlier Q.call (fun j => Fin.elim0 j) hQ U hdom sequence htail G E H e jet hbase hE hAdmit hHreg hH
    hreg hvalue hjets regimes L large words

theorem finite_first_concrete_reduction :
    type_of% (@finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem finite_first_forward_reduction :
    type_of% (@finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

theorem large_branch_reduction_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
      {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)
    {a d0 b calls : ℕ} (K : ScalarKernel a)
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b)
    (hold : ∀ j, planSource (earlier j).primitive.library)
    (hnew : planSource source.primitive.library)
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a (d0 + b))
    (E : Fin (d0 + b) → TerminalExpression (largePackedCalls earlier source))
    (H : Fin a → Fin (d0 + b) → TerminalExpression (largePackedCalls earlier source))
    (e : TerminalExpression (largePackedCalls earlier source))
    (jet : List (Fin a) → TerminalExpression (largePackedCalls earlier source))
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((largePackedCalls earlier source) j).arguments z ∈
        ((largePackedCalls earlier source) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (largePackedCalls earlier source j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) :=
  complete_kernel_graph_large_linear_reduction_with_sources planSource cohortSources K U hdom sequence htail G
    (largePackedCalls earlier source) E H e jet hbase hE hAdmit hHreg hH hreg hvalue hjets
    (terminalAppendedCallFamily_librarySources planSource earlier source hold hnew) regimes L large words

theorem large_branch_concrete_reduction :
    type_of% (@large_branch_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @large_branch_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem large_branch_forward_reduction :
    type_of% (@large_branch_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @large_branch_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

end Hilbert16.RawPackets
