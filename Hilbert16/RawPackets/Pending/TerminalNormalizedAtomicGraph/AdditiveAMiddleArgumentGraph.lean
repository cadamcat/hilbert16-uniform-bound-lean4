import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFiniteExpressionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFiniteExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioStateJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Constructing the actual middle argument graph from its first state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

/-- The produced first transfer state supplies the independent middle
input. The positive action-ratio graph retains the original coordinates,
finite equations and full old chain rule on the SAME open base.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_middle_argument_graph_from_state (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (hsub : U ⊆ additiveAMiddleCutDomain C A) (value : Space a → ℝ)
    (sequence : ℕ → Space a)
    (state : TerminalTransferStateGraph (additiveAExtendedEndpointGraph C A hA) U value sequence)
    (hsource : ∀ x ∈ U, additiveAMiddleArguments C Q A x (value x) ∈ Q.room.kernel.domain) :
    AdditiveAMiddleArgumentGraph C Q A hA U value sequence := by
  obtain ⟨r, calls, f, G, P, E, H, oldjet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hvalue, hjetreg, hjets, sources, regimes⟩ := state
  let d := ((3 + 2) + r) + 1
  have hcut : G.base ⊆ additiveAMiddleCutDomain C A := fun _ hx => hsub (by rwa [← hbase])
  let T := additiveAMiddleRatioStateGraph C P A hA G hcut
  let P' := fun j => terminalExtendCall 1 (P j)
  let H' := terminalStateBranchPartials H (additiveAMiddleRatioFamily C P A)
  let v₀ : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  let v := terminalExtendExpression 1 v₀
  let args := additiveAMiddleFiniteExpressions C P' Q A v
  have hTbranch (x : Space a) : T.branch x =
      Fin.append (G.branch x) (fun _ : Fin 1 => (additiveAMiddleRatioExpression C A).eval x) :=
    additiveAMiddleRatioStateGraph_branch C P A hA G hcut x
  have hproject (x : Space a) : terminalExtensionOldProjection a d 1 (Fin.append x (T.branch x)) =
      Fin.append x (G.branch x) := by rw [hTbranch, terminalExtensionOldProjection_append]
  have hpositive (z : Space (a + (d + 1))) (hz : z ∈ T.ambient) :
      0 < terminalExtensionNewProjection a d 1 z 0 := hz.2 0
  have hargreg (z : Space (a + (d + 1))) (hz : z ∈ T.ambient) : ∀ j, (args j).RegularAt z :=
    additiveAMiddleFiniteExpressions_regular C P' Q A v z
      ((terminalExtendExpression_regular _ _ _).mpr trivial) (hpositive z hz)
  have hargs (x : Space a) (hx : x ∈ U) :
      (fun j => (args j).eval (Fin.append x (T.branch x))) = additiveAMiddleArguments C Q A x (value x) := by
    have htie : terminalExtensionNewProjection a d 1 (Fin.append x (T.branch x)) 0 =
        (additiveAMiddleRatioExpression C A).eval (firstBlockCLM a (d + 1) (Fin.append x (T.branch x))) := by
      rw [hTbranch, terminalExtensionNewProjection_append, terminal_firstBlock_append]
    have heval := additiveAMiddleFiniteExpressions_eval C P' Q A v (Fin.append x (T.branch x))
      (by simpa only [terminal_firstBlock_append] using (additiveAAction_admitted C (hsub hx).1).1.ne') htie
    rw [terminal_firstBlock_append] at heval
    refine heval.trans ?_
    congr 1
    change (terminalExtendExpression 1 v₀).eval _ = value x
    rw [terminalExtendExpression_eval, hproject, terminalStateCoordinate_eval]
    simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply, terminal_lastBlock_append] using hvalue x hx
  let V := T.ambient ∩ (fun z => (fun j => (args j).eval z)) ⁻¹' Q.room.kernel.domain
  have hV : IsOpen V :=
    (show ContinuousOn (fun z => (fun j => (args j).eval z)) T.ambient from
      fun z hz => (AnalyticAt.pi fun j => TerminalExpression.analyticAt_eval (args j) (hargreg z hz j)).continuousAt.continuousWithinAt).isOpen_inter_preimage
        T.ambient_open Q.room.kernel.domain_open
  have htied (x : Space a) (hx : x ∈ T.base) : Fin.append x (T.branch x) ∈ V := by
    refine ⟨(T.tied x hx).1, ?_⟩
    have hxu : x ∈ U := by rwa [← hbase]
    change (fun j => (args j).eval (Fin.append x (T.branch x))) ∈ Q.room.kernel.domain
    exact (hargs x hxu).symm ▸ hsource x hxu
  let R := terminalRegularGraphWithin T V hV htied
  let jet := fun word j => terminalBranchJet H' word (args j)
  have hRbase : R.base = U := hbase
  have hHreg' (z : Space (a + (d + 1))) (hz : z ∈ R.ambient) : ∀ i j, (H' i j).RegularAt z :=
    additiveAMiddleRatioStateGraph_partials_regular C P A hA G hcut H hHreg z hz.1
  have hH' (x : Space a) (hx : x ∈ R.base) (i : Fin a) (j : Fin (d + 1)) :
      (H' i j).eval (Fin.append x (R.branch x)) = fderiv ℝ R.branch x (Pi.single i 1) j :=
    additiveAMiddleRatioStateGraph_partials_derivative C P A hA G hcut H
      (fun y hy => hH y (by rwa [← hbase])) hx i j
  refine ⟨r, calls, f, R, P', terminalStateEquationExpressions E (additiveAMiddleRatioFamily C P A), H', args, jet,
    hRbase, ?_, ?_, ?_, ?_, hHreg', ?_, ?_, ?_, ?_, ?_, ?_, hargs, ?_, ?_, sources, ?_⟩
  · intro x
    change firstBlockCLM ((3 + 2) + r) 1 (firstBlockCLM d 1 (T.branch x)) = _
    rw [hTbranch, terminal_firstBlock_append]
    exact hbranch x
  · intro z hz
    exact hamb _ hz.1.1.1
  · intro z hz
    exact additiveAMiddleRatioStateGraph_finite C P A hA G hcut E hE z hz.1
  · intro z hz j
    rw [terminalExtendCall_arguments]
    exact hP _ hz.1.1.1 j
  · intro x hx
    exact hH' x (by rwa [hRbase])
  · intro x hx
    change lastBlockCLM ((3 + 2) + r) 1 (firstBlockCLM d 1 (T.branch x)) 0 = _
    rw [hTbranch, terminal_firstBlock_append]
    exact hvalue x hx
  · intro x
    change lastBlockCLM d 1 (T.branch x) 0 = _
    rw [hTbranch, terminal_lastBlock_append]
  · intro z hz
    exact hpositive z hz.1
  · intro z hz
    exact hargreg z hz.1
  · intro z hz
    exact hz.2.2
  · intro z hz word j
    exact terminalBranchJet_regular H' word (args j) z (hHreg' z hz) (hargreg z hz.1 j)
  · intro word j x hx
    have heval := terminalBranchJet_eval R.branch H' word (args j) R.base R.base_open R.branch_analytic
      (fun y hy => hHreg' _ (R.tied y hy).1) hH' (fun y hy => hargreg _ (R.tied y hy).1.1 j)
      x (by rwa [hRbase])
    refine heval.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    filter_upwards [(hRbase ▸ R.base_open).mem_nhds hx] with y hy
    exact congrFun (hargs y hy) j
  · intro j
    obtain ⟨regime⟩ := regimes j
    exact ⟨terminalExtendedCallRegime 1 (P j) _ _ (fun n => hproject (sequence n)) regime⟩

end Hilbert16.RawPackets
