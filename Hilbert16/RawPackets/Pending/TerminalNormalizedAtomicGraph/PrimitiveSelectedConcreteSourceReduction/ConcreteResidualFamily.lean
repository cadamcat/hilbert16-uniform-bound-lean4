import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLocalTransferCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddleArgumentCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteTransferStateCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The middle residual family from the transfer witnesses

The local transfer flattens the residual call. The state graph extends
that flatten once, and the middle-argument graph extends it again. Those
are `stateResidualCall` and `middleResidualCall`.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {S0 : StableSpec} {η : Space S0.ordinaryDimension}
  {field : StableResidualField S0 η}

theorem stateResidual_from_local_transfer
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    (G : RegularGraph a (3 + 2))
    (E : Fin (3 + 2) → CallFreeTerminalExpression (a + (3 + 2)))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (H : Fin a → Fin (3 + 2) → CallFreeTerminalExpression (a + (3 + 2)))
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (f : Fin (residualBase S0) → CallFreeTerminalExpression (a + (3 + 2)))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x)))
    (V : Set (Space (a + ((3 + 2) + residualBase S0)))) (hV : IsOpen V)
    (htied : ∀ x ∈ U, Fin.append x ((terminalLocalGraphExtension G f U hU hsub hf).branch x) ∈ V)
    (e : TerminalExpression (residualStep0 (a := a) Qe))
    (he : ∀ z ∈ (terminalRegularGraphWithin (terminalLocalGraphExtension G f U hU hsub hf) V hV htied).ambient,
      e.RegularAt (terminalFlattenCoordinates a (3 + 2) (residualBase S0) z))
    (hp : ∀ z ∈ (terminalRegularGraphWithin (terminalLocalGraphExtension G f U hU hsub hf) V hV htied).ambient,
      ∀ j, (terminalFlattenCall (a := a) (d := 3 + 2) (r := residualBase S0)
        ((residualStep0 (a := a) Qe) j)).arguments z ∈
        ((residualStep0 (a := a) Qe) j).primitive.kernel.domain)
    (value : Space a → ℝ)
    (hid : ∀ x ∈ U, e.eval (terminalGraphLift f (terminalBranchLift G.branch x)) = value x)
    (sequence : ℕ → Space a)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime
      (terminalFlattenCall (a := a) (d := 3 + 2) (r := residualBase S0) ((residualStep0 (a := a) Qe) j))
      (fun n => Fin.append (sequence n) ((terminalLocalGraphExtension G f U hU hsub hf).branch (sequence n))))) :
    ∃ Pstate : Fin 1 → PrimitiveCall (a + (((3 + 2) + residualBase S0) + 1)),
      Pstate = stateResidualCall (a := a) Qe ∧
      ∀ j, PrimitiveLibraryConcretePlanSources (Pstate j).primitive.library := by
  obtain ⟨T, Pflat, Eflat, eflat, jflat, hflat, hsrcF, hbase, hbranch, hamb, hEf, hPf, hregf,
      hidf, _, _, hregimes⟩ :=
    terminal_local_transfer_graph_concrete_calls G E hE H hHreg hH f U hU hsub hf V hV htied
      (residualStep0 Qe) e he hp value hid sequence (fun _ => hQe) regimes
  obtain ⟨_, Pstate, _, _, _, hstate, hsrcS, _⟩ :=
    terminal_transfer_state_graph_concrete_calls G H hHreg hH U hsub value sequence f T Pflat Eflat
      eflat hbase hbranch hamb hEf hPf jflat hregf hidf hsrcF hregimes
  refine ⟨Pstate, ?_, hsrcS⟩
  rw [hstate]
  exact state_of_flattened Qe hflat

variable {K : ScalarKernel a} {S : AdditiveASpec}

theorem middleResidual_of_state_family
    (Qe : StableResidualSource field)
    (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (hsub : U ⊆ additiveAMiddleCutDomain C A) (value : Space a → ℝ)
    (sequence : ℕ → Space a)
    (hsource : ∀ x ∈ U, additiveAMiddleArguments C Q A x (value x) ∈ Q.room.kernel.domain)
    (f : Fin (residualBase S0) → CallFreeTerminalExpression (a + (3 + 2)))
    (G : RegularGraph a (((3 + 2) + residualBase S0) + 1))
    (P : Fin 1 → PrimitiveCall (a + (((3 + 2) + residualBase S0) + 1)))
    (hP : P = stateResidualCall (a := a) Qe)
    (E : Fin (((3 + 2) + residualBase S0) + 1) → TerminalExpression P)
    (H : Fin a → Fin (((3 + 2) + residualBase S0) + 1) → TerminalExpression P)
    (hbase : G.base = U)
    (hbranch : ∀ x, firstBlockCLM ((3 + 2) + residualBase S0) 1 (G.branch x) =
      Fin.append ((additiveAExtendedEndpointGraph C A hA).branch x)
        (terminalExplicitBranch f (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))))
    (hamb : ∀ z ∈ G.ambient,
      let p := terminalExtensionOldProjection a (3 + 2) (residualBase S0)
        (terminalExtensionOldProjection a ((3 + 2) + residualBase S0) 1 z)
      p ∈ (additiveAExtendedEndpointGraph C A hA).ambient ∧ ∀ j, (f j).RegularAt p)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hArg : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hvalue : ∀ x ∈ U, lastBlockCLM ((3 + 2) + residualBase S0) 1 (G.branch x) 0 = value x)
    (hsrc : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n))))) :
    ∃ Pmid : Fin 1 → PrimitiveCall (a + ((((3 + 2) + residualBase S0) + 1) + 1)),
      Pmid = middleResidualCall (a := a) Qe ∧
      ∀ j, PrimitiveLibraryConcretePlanSources (Pmid j).primitive.library := by
  obtain ⟨_, Pmid, _, _, _, _, hmid, hsrcM, _⟩ :=
    additiveA_middle_argument_graph_concrete_calls C Q A hA U hsub value sequence hsource f G P E H
      hbase hbranch hamb hE hArg hHreg hH hvalue hsrc regimes
  refine ⟨Pmid, ?_, hsrcM⟩
  rw [hmid]
  exact middleResidualCall_of_state Qe hP

end Hilbert16.RawPackets
