import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogDerivativeIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite last piece on the packed middle graph

The restricted ambient makes the finite arguments regular and keeps them
inside the operation ball. The analytic last expression therefore has the
branch jets of the kernel transfer.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
      {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

include cohortSources in
theorem additiveA_finite_last_reduction_with_sources {d0 b calls : ℕ}
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall b)
    (hold : ∀ j, planSource (earlier j).primitive.library)
    (hnew : planSource source.primitive.library)
    (A : ℝ) (hA : 1 < A) (right : Bool)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (G : RegularGraph a ((d0 + b) + 1))
    (H : Fin a → Fin ((d0 + b) + 1) → TerminalExpression (finitePackedCalls earlier source))
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + ((d0 + b) + 1)))
    (v : TerminalExpression (finitePackedCalls earlier source)) (value : Space a → ℝ)
    (data : LastEndpointArgumentData C A right (.finite op) G (finitePackedCalls earlier source)
      H ι v value)
    (E : Fin ((d0 + b) + 1) → TerminalExpression (finitePackedCalls earlier source))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j, ((finitePackedCalls earlier source) j).arguments z ∈
      ((finitePackedCalls earlier source) j).primitive.kernel.domain)
    (htransfer : ∀ x ∈ G.base, op.value (additiveAEndpointFiniteStateArguments C A right
      (x, value x)) = K.transfer x)
    (sequence : ℕ → Space a)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls earlier source j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ G.base)
    (hdom : G.base ⊆ K.domain) (L : Space a →L[ℝ] ℝ)
    (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨M, hMbase, hMbranch, hMeq, hsub, hfinreg, _, hfineval, _, _, _, _, hball⟩ := data
  let e : TerminalExpression (finitePackedCalls earlier source) :=
    .analytic (a := S.ordinaryDimension + S.slow.count + 3 + 1) op
      (additiveAProjectedEndpointFinite C (finitePackedCalls earlier source) ι A right v)
  let jet : List (Fin a) → TerminalExpression (finitePackedCalls earlier source) :=
    fun word => terminalBranchJet H word e
  have he (z : Space (a + ((d0 + b) + 1))) (hz : z ∈ M.ambient) : e.RegularAt z :=
    ⟨hfinreg z hz, hball z hz⟩
  have hvalue (x : Space a) (hx : x ∈ G.base) :
      e.eval (Fin.append x (M.branch x)) = K.transfer x := by
    change op.value (fun j => (additiveAProjectedEndpointFinite C (finitePackedCalls earlier source)
      ι A right v j).eval (Fin.append x (M.branch x))) = _
    rw [(hfineval x hx).1]
    exact htransfer x hx
  have hreg (z : Space (a + ((d0 + b) + 1))) (hz : z ∈ M.ambient) :
      e.RegularAt z ∧ ∀ word, (jet word).RegularAt z :=
    ⟨he z hz, fun word => terminalBranchJet_regular H word e z
      (fun i j => hHreg z (hsub hz) i j) (he z hz)⟩
  have hjets (word : List (Fin a)) (x : Space a) (hx : x ∈ G.base) :
      (jet word).eval (Fin.append x (M.branch x)) = independentJet word K.transfer x := by
    have hjet := terminalBranchJet_eval G.branch H word e G.base G.base_open G.branch_analytic
      (fun y hy i j => hHreg _ (G.tied y hy).1 i j) hH
      (fun y hy => he _ (by
        rw [terminalBranchLift, ← hMbranch]
        exact (M.tied y (hMbase ▸ hy)).1)) x hx
    have hpt : Fin.append x (M.branch x) = terminalBranchLift G.branch x := by
      rw [terminalBranchLift, hMbranch]
    rw [hpt]
    refine hjet.trans ?_
    apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
    filter_upwards [G.base_open.mem_nhds hx] with y hy
    rw [show terminalBranchLift G.branch y = Fin.append y (M.branch y) by
      rw [terminalBranchLift, hMbranch]]
    exact hvalue y hy
  have hHL (x : Space a) (hx : x ∈ G.base) (i : Fin a) (j : Fin ((d0 + b) + 1)) :
      (H i j).eval (Fin.append x (M.branch x)) = fderiv ℝ M.branch x (Pi.single i 1) j := by
    rw [hMbranch]
    exact hH x hx i j
  have hEL (z : Space (a + ((d0 + b) + 1))) (hz : z ∈ M.ambient) :
      ∀ j, (E j).RegularAt z ∧ (E j).eval z = M.equation z j := by
    intro j
    have h := hE z (hsub hz) j
    rw [← hMeq] at h
    exact h
  exact finite_branch_reduction_with_sources planSource cohortSources K earlier source hold hnew G.base hdom sequence htail M E H
    e jet hMbase hEL (fun z hz => hAdmit z (hsub hz)) (fun z hz i j => hHreg z (hsub hz) i j) hHL
    hreg hvalue hjets (by
      intro j
      simpa [hMbranch] using regimes j) L large words

theorem additiveA_finite_last_concrete_reduction :
    type_of% (@additiveA_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @additiveA_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem additiveA_finite_last_forward_reduction :
    type_of% (@additiveA_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @additiveA_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

end Hilbert16.RawPackets
