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
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteFirst
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceOutputStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Last piece expression on the finite first output

The output coordinate is the composed middle. The finite last operation
evaluates to the kernel transfer on that coordinate.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

variable (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
      {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveA_finite_first_last_expression
    {d calls : ℕ}
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite op)
    (F : RegularGraph a (d + 1)) (P : Fin calls → PrimitiveCall (a + (d + 1)))
    (hcoord : ∀ x ∈ F.base, lastBlockCLM d 1 (F.branch x) 0 =
      additiveAComposedMiddle C Qm A pieces x)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + (d + 1)))
    (hproj : ∀ x, (fun j => (Fin.append x (F.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hcomp : F.base ⊆ additiveACompositionDomain C Qm A pieces) {x : Space a}
    (hx : x ∈ F.base) :
    (TerminalExpression.analytic (a := S.ordinaryDimension + S.slow.count + 3 + 1) op
        (additiveAProjectedEndpointFinite C P ι A (!additiveAFirstEndpoint S)
          (terminalStateCoordinate P (0 : Fin 1)))).eval
      (Fin.append x (F.branch x)) = K.transfer x := by
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  have hv : v.eval (Fin.append x (F.branch x)) = additiveAComposedMiddle C Qm A pieces x := by
    rw [terminalStateCoordinate_eval]
    simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply,
      terminal_lastBlock_append] using hcoord x hx
  exact additiveA_finite_last_expression_transfer C Qm A hA pieces sequence hpieces op hlast P ι v
    (hcomp hx) (hproj x) hv

theorem additiveA_finite_first_output_projection
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces₀ : Bool → AdditiveAEndpointPiece S)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces₀ (additiveAFirstEndpoint S) = .finite op)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (full : AdditiveAFullCompositionAt C Qm A sequence)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n)))) :
    ∃ (r : ℕ) (F : RegularGraph a (((((3 + 2) + r) + 1) + 1) + Qm.call.argumentCount + 1)),
      ∀ x, (fun j => (Fin.append x (F.branch x))
          (additiveALastOriginalEmbedding a r Qm.call.argumentCount j)) =
        Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x) := by
  obtain ⟨hcall, _⟩ := additiveA_finite_first_middle_elim C Qm hQm A hA pieces₀ op hfirst sequence
    hbase full room
  obtain ⟨_, _, _, _, hgraph, _, _⟩ := hcall
  obtain ⟨r, _, f, G, P, _, _, args, _, _, hbranch, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hsource⟩ := hgraph
  obtain ⟨Tsrc, _, _, _, _, hTbranch, _, _, _, _, _, _, _, _, _, _, state⟩ :=
    terminal_source_output_state_graph G P Qm.call args _ sequence hsource
  obtain ⟨F, _, _, _, _, hFbranch, _⟩ := state
  let t := ((((3 + 2) + r) + 1) + 1)
  let d := t + Qm.call.argumentCount
  have hFproject (x : Space a) : terminalExtensionOldProjection a d 1 (Fin.append x (F.branch x)) =
      Fin.append x (Tsrc.branch x) :=
    (congrArg (fun w : Space (d + 1) => terminalExtensionOldProjection a d 1 (Fin.append x w))
      (hFbranch x)).trans (terminalExtensionOldProjection_append x (Tsrc.branch x) _)
  have hTproject (x : Space a) :
      terminalExtensionOldProjection a t Qm.call.argumentCount (Fin.append x (Tsrc.branch x)) =
        Fin.append x (G.branch x) :=
    (congrArg (fun w : Space (t + Qm.call.argumentCount) =>
        terminalExtensionOldProjection a t Qm.call.argumentCount (Fin.append x w)) (hTbranch x)).trans
      (terminalExtensionOldProjection_append x (G.branch x)
        (fun j : Fin Qm.call.argumentCount => (args j).eval (Fin.append x (G.branch x))))
  refine ⟨r, F, fun x => ?_⟩
  refine (additiveALastOriginalEmbedding_projection _).trans ?_
  refine (congrArg (additiveAMiddleOriginalProjection (a := a) r)
    ((congrArg (terminalExtensionOldProjection a t Qm.call.argumentCount) (hFproject x)).trans
      (hTproject x))).trans ?_
  exact additiveAMiddleOriginalProjection_branch C A hA G f hbranch x

open Set Filter
open scoped Topology

include cohortSources in
theorem additiveA_finite_first_reduction_with_sources
    {d0 : ℕ}
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite op)
    (earlier : Fin 0 → PrimitiveCall (a + d0))
    (G : RegularGraph a ((d0 + Qm.call.argumentCount) + 1))
    (H : Fin a → Fin ((d0 + Qm.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls earlier Qm.call))
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (E : Fin ((d0 + Qm.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls earlier Qm.call))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j, ((finitePackedCalls earlier Qm.call) j).arguments z ∈
      ((finitePackedCalls earlier Qm.call) j).primitive.kernel.domain)
    (hcoord : ∀ x ∈ G.base, lastBlockCLM (d0 + Qm.call.argumentCount) 1 (G.branch x) 0 =
      additiveAComposedMiddle C Qm A pieces x)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + ((d0 + Qm.call.argumentCount) + 1)))
    (hproj : ∀ x, (fun j => (Fin.append x (G.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hcomp : G.base ⊆ additiveACompositionDomain C Qm A pieces)
    (data : LastEndpointArgumentData C A (!additiveAFirstEndpoint S) (.finite op) G
      (finitePackedCalls earlier Qm.call) H ι (terminalStateCoordinate
        (finitePackedCalls earlier Qm.call) (0 : Fin 1))
      (fun x => additiveAComposedMiddle C Qm A pieces x))
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls earlier Qm.call j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ G.base)
    (hdom : G.base ⊆ K.domain)
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  let P := finitePackedCalls earlier Qm.call
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  let e : TerminalExpression P := .analytic (a := S.ordinaryDimension + S.slow.count + 3 + 1) op
    (additiveAProjectedEndpointFinite C P ι A (!additiveAFirstEndpoint S) v)
  let jet : List (Fin a) → TerminalExpression P := fun word => terminalBranchJet H word e
  obtain ⟨M, hMbase, hMbranch, hMeq, hsub, hfinreg, _, _, _, _, _, _, hball⟩ := data
  have he (z : Space (a + ((d0 + Qm.call.argumentCount) + 1))) (hz : z ∈ M.ambient) :
      e.RegularAt z := ⟨hfinreg z hz, hball z hz⟩
  have hvalue (x : Space a) (hx : x ∈ G.base) :
      e.eval (Fin.append x (G.branch x)) = K.transfer x :=
    additiveA_finite_first_last_expression C Qm A hA pieces sequence hpieces op hlast G P hcoord ι
      hproj hcomp hx
  have hreg (z) (hz : z ∈ M.ambient) : e.RegularAt z ∧ ∀ word, (jet word).RegularAt z :=
    ⟨he z hz, fun word => terminalBranchJet_regular H word e z
      (fun i j => hHreg z (hsub hz) i j) (he z hz)⟩
  have hjets (word : List (Fin a)) (x : Space a) (hx : x ∈ G.base) :
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x := by
    have hjet := terminalBranchJet_eval G.branch H word e G.base G.base_open G.branch_analytic
      (fun y hy i j => hHreg _ (G.tied y hy).1 i j) hH
      (fun y hy => by
        have hm : Fin.append y (M.branch y) ∈ M.ambient := (M.tied y (hMbase ▸ hy)).1
        rw [hMbranch] at hm
        exact he _ hm) x hx
    refine hjet.trans ?_
    apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
    filter_upwards [G.base_open.mem_nhds hx] with y hy
    exact hvalue y hy
  exact finite_first_reduction_with_sources planSource cohortSources K Qm hQm earlier G.base hdom sequence htail M E H e jet
    hMbase (fun z hz j => by
      have h := hE z (hsub hz) j
      rw [← hMeq] at h
      exact h) (fun z hz => hAdmit z (hsub hz)) (fun z hz i j => hHreg z (hsub hz) i j)
    (fun x hx i j => by rw [hMbranch]; exact hH x hx i j) hreg
    (fun x hx => by rw [hMbranch]; exact hvalue x hx)
    (fun word x hx => by rw [hMbranch]; exact hjets word x hx)
    (by intro j; simpa [hMbranch] using regimes j) L large words

theorem additiveA_finite_first_concrete :
    type_of% (@additiveA_finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @additiveA_finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem additiveA_finite_first_forward :
    type_of% (@additiveA_finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @additiveA_finite_first_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

end Hilbert16.RawPackets
