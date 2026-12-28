import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstLargeTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLocalTransferCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddlePackedReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteTransferStateCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFlattenedGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plan on the first large endpoint call

The transfer graph is the original one. Its single call is the stable
residual call, so that call keeps the concrete plan of the residual library.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {center : Space (S.ordinaryDimension + S.slow.count + 2)}
  (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
  (Q : StableResidualSource B)

theorem additiveA_first_large_transfer_concrete (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hsource : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n))) :
    TerminalLocalTransferGraph (additiveAExtendedEndpointGraph C A hA) U
      (fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A
        (additiveAFirstEndpoint S) (x, K.input x)) sequence ∧
      ∀ j : Fin 1, PrimitiveLibraryConcretePlanSources
        (stableResidualGraphCall (a := a + (3 + 2)) Q).primitive.library :=
  ⟨additiveA_first_large_transfer_graph C b B Q A hA D op U hU hsub hop hsource sequence hbase room,
    concretePlan_oneStableCall Q hQ⟩

theorem additiveA_first_large_transfer_flattened (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hsource : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n))) :
    ∃ (T : RegularGraph a ((3 + 2) + (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)))
      (P' : Fin 1 → PrimitiveCall
        (a + ((3 + 2) + (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1))))
      (E' : Fin ((3 + 2) + (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)) →
        TerminalExpression P')
      (e' : TerminalExpression P')
      (jet : List (Fin a) → TerminalExpression P'),
      P' = (fun j => terminalFlattenCall ((fun _ : Fin 1 => stableResidualGraphCall Q) j)) ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (P' j).primitive.library) ∧
      T.base = U ∧
      (∀ x, T.branch x = Fin.append ((additiveAExtendedEndpointGraph C A hA).branch x)
        (terminalExplicitBranch
          (additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
            (additiveAExtendedOriginalInputExpression C Fin.elim0))
          (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))) ∧
      (∀ z ∈ T.ambient,
        terminalExtensionOldProjection a (3 + 2)
            (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) z ∈
          (additiveAExtendedEndpointGraph C A hA).ambient ∧
        ∀ j, (additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S)
          D op (additiveAExtendedOriginalInputExpression C Fin.elim0) j).RegularAt
          (terminalExtensionOldProjection a (3 + 2)
            (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) z)) ∧
      (∀ z ∈ T.ambient, ∀ j, (E' j).RegularAt z ∧ (E' j).eval z = T.equation z j) ∧
      (∀ z ∈ T.ambient, ∀ j, (P' j).arguments z ∈ (P' j).primitive.kernel.domain) ∧
      (∀ z ∈ T.ambient, e'.RegularAt z ∧ ∀ word, (jet word).RegularAt z) ∧
      (∀ x ∈ U, e'.eval (Fin.append x (T.branch x)) =
        (AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
          (x, K.input x)) ∧
      (∀ word x, x ∈ U → (jet word).eval (Fin.append x (T.branch x)) =
        independentJet word (fun y => (AdditiveAEndpointPiece.large center b B Q D op).value C A
          (additiveAFirstEndpoint S) (y, K.input y)) x) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (P' j)
        (fun n => Fin.append (sequence n) (T.branch (sequence n)))) := by
  let G := additiveAExtendedEndpointGraph C A hA
  have hGsub : U ⊆ G.base := hsub
  let r := ((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1
  let f := additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  have hf (x : Space a) (hx : x ∈ U) : ∀ j, (f j).RegularAt (Fin.append x (G.branch x)) := by
    apply additiveAExtendedEndpointResidualExpressions_regular C Fin.elim0 A hA _ D op _
      (G.tied x (hGsub hx)).1 (additiveAExtendedOriginalInputExpression_regular C Fin.elim0 _)
    · rw [additiveAExtendedEndpointClockExpression_eval C Fin.elim0 A hA _ (hsub hx)]
      exact (additiveAEndpointActionLength_positive C A hA _ (hsub hx)).ne'
    · rw [additiveAFirstEndpointFastExpressions_eval C Fin.elim0 A hA (hsub hx)]
      exact hop x hx
  let L := terminalLocalGraphExtension G f U hU hGsub hf
  let V := terminalExtensionNewProjection a (3 + 2) r ⁻¹' Q.room.kernel.domain
  have hV : IsOpen V := Q.room.kernel.domain_open.preimage
    (terminalExtensionNewProjection a (3 + 2) r).continuous
  have htied (x : Space a) (hx : x ∈ U) : Fin.append x (L.branch x) ∈ V := by
    change terminalExtensionNewProjection a (3 + 2) r _ ∈ Q.room.kernel.domain
    rw [terminalLocalGraphExtension_branch, terminalExtensionNewProjection_append]
    change (fun j => (f j).eval (Fin.append x (G.branch x))) ∈ Q.room.kernel.domain
    rw [additiveAFirstEndpointResidualExpressions_eval C Fin.elim0 A hA D op (hsub hx)]
    exact hsource x hx
  let P : Fin 1 → PrimitiveCall ((a + (3 + 2)) + r) := fun _ => stableResidualGraphCall Q
  have harg (n : ℕ) : (terminalFlattenCall (P 0)).arguments
      (Fin.append (sequence n) (L.branch (sequence n))) =
      additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op (sequence n) := by
    rw [terminalFlattenCall_arguments, terminalLocalGraphExtension_flatten]
    exact (stableResidualGraphCall_arguments (a := a + (3 + 2)) Q
      (terminalBranchLift G.branch (sequence n))
      (terminalExplicitBranch f (terminalBranchLift G.branch (sequence n)))).trans
        (additiveAFirstEndpointResidualExpressions_eval C Fin.elim0 A hA D op (hbase n))
  let newRoom := stableResidualFlattenedGraphRoom (a := a) (d := 3 + 2) Q _ _ room harg
  obtain ⟨T, P', E', e', jet, hP', hsrc', hbaseT, hbranch, hamb, hE, hPadm, hreg, hid, hjets, _,
      hregimes⟩ :=
    terminal_local_transfer_graph_concrete_calls G (additiveAExtendedEndpointEquations C A)
      (fun z hz => additiveAExtendedEndpointEquations_finite C A hA z hz)
      (additiveAExtendedEndpointPartials C Fin.elim0 A)
      (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
      (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
      f U hU hGsub hf V hV htied P (.primitive 0 [])
      (by
        intro z hz
        change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈
          Q.room.kernel.domain
        rw [terminalFlattenCoordinates_last]
        exact hz.2)
      (by
        intro z hz j
        rw [terminalFlattenCall_arguments]
        change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈
          Q.room.kernel.domain
        rw [terminalFlattenCoordinates_last]
        exact hz.2)
      (fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A
        (additiveAFirstEndpoint S) (x, K.input x))
      (by
        intro x hx
        change Q.room.kernel.transfer
            ((stableResidualGraphCall Q).arguments
              (terminalGraphLift f (terminalBranchLift G.branch x))) =
          Q.room.kernel.transfer (additiveAEndpointResidualStateArguments C A
            (additiveAFirstEndpoint S) D op (x, K.input x))
        have hargs := additiveAExtendedEndpointResidualExpressions_eval C Fin.elim0 A hA
          (additiveAFirstEndpoint S) D op (additiveAExtendedOriginalInputExpression C Fin.elim0)
          (hsub hx)
        rw [additiveAExtendedOriginalInputExpression_eval C Fin.elim0 A hA (hsub hx)] at hargs
        exact congrArg Q.room.kernel.transfer
          ((stableResidualGraphCall_arguments (a := a + (3 + 2)) Q
            (terminalBranchLift G.branch x)
            (terminalExplicitBranch f (terminalBranchLift G.branch x))).trans hargs))
      sequence (fun _ => hQ) (fun _ => ⟨.large newRoom⟩)
  exact ⟨T, P', E', e', jet, hP', hsrc', hbaseT, hbranch, hamb, hE, hPadm, hreg, hid, hjets,
    hregimes⟩

theorem additiveA_first_large_transfer_state (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hsource : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n))) :
    ∃ P' : FlatFamily a ((3 + 2) + residualBase b.spec),
      (fun j => terminalExtendCall (a := a) (d := (3 + 2) + residualBase b.spec) 1 (P' j)) =
        stateResidualCall (a := a) Q ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (P' j).primitive.library) ∧
      (∀ j, PrimitiveLibraryConcretePlanSources
        (terminalExtendCall (a := a) (d := (3 + 2) + residualBase b.spec) 1 (P' j)).primitive.library) := by
  obtain ⟨_, P', _, _, _, hP', hsrc, _⟩ := additiveA_first_large_transfer_flattened C b B Q hQ A hA D op U hU
    hsub hop hsource sequence hbase room
  refine ⟨P', ?_, hsrc, fun j => concretePlan_extendCall 1 (P' j) (hsrc j)⟩
  rw [hP']
  exact state_of_flattened (a := a) Q (by rfl)

theorem additiveA_first_large_transfer_state_graph (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hsource : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n))) :
    ∃ (T : RegularGraph a (((3 + 2) + residualBase b.spec) + 1))
      (P' : FlatFamily a (((3 + 2) + residualBase b.spec) + 1))
      (E' : Fin (((3 + 2) + residualBase b.spec) + 1) → TerminalExpression P')
      (H' : Fin a → Fin (((3 + 2) + residualBase b.spec) + 1) → TerminalExpression P')
      (jet : List (Fin a) → TerminalExpression P'),
      P' = stateResidualCall (a := a) Q ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (P' j).primitive.library) ∧
      T.base = U ∧
      (∀ x, firstBlockCLM ((3 + 2) + residualBase b.spec) 1 (T.branch x) =
        Fin.append ((additiveAExtendedEndpointGraph C A hA).branch x)
          (terminalExplicitBranch
            (additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
              (additiveAExtendedOriginalInputExpression C Fin.elim0))
            (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))) ∧
      (∀ z ∈ T.ambient,
        let p := terminalExtensionOldProjection a (3 + 2) (residualBase b.spec)
          (terminalExtensionOldProjection a ((3 + 2) + residualBase b.spec) 1 z)
        p ∈ (additiveAExtendedEndpointGraph C A hA).ambient ∧
          ∀ j, (additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S)
            D op (additiveAExtendedOriginalInputExpression C Fin.elim0) j).RegularAt p) ∧
      (∀ z ∈ T.ambient, ∀ j, (E' j).RegularAt z ∧ (E' j).eval z = T.equation z j) ∧
      (∀ z ∈ T.ambient, ∀ j, (P' j).arguments z ∈ (P' j).primitive.kernel.domain) ∧
      (∀ z ∈ T.ambient, ∀ i j, (H' i j).RegularAt z) ∧
      (∀ x ∈ U, ∀ i j, (H' i j).eval (Fin.append x (T.branch x)) =
        fderiv ℝ T.branch x (Pi.single i 1) j) ∧
      (∀ x ∈ U, lastBlockCLM ((3 + 2) + residualBase b.spec) 1 (T.branch x) 0 =
        (AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
          (x, K.input x)) ∧
      (∀ z ∈ T.ambient, ∀ word, (jet word).RegularAt z) ∧
      (∀ word x, x ∈ U → (jet word).eval (Fin.append x (T.branch x)) =
        independentJet word (fun y => (AdditiveAEndpointPiece.large center b B Q D op).value C A
          (additiveAFirstEndpoint S) (y, K.input y)) x) ∧
      (∀ j, PrimitiveLibraryChartCohortSources (P' j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (P' j)
        (fun n => Fin.append (sequence n) (T.branch (sequence n)))) :=
  match additiveA_first_large_transfer_flattened C b B Q hQ A hA D op U hU hsub hop hsource
      sequence hbase room with
  | ⟨Tflat, Pflat, Eflat, eflat, jflat, hflat, hsrc, hbaseT, hbranch, hamb, hE, hPadm, hreg,
      hid, _, hregimes⟩ =>
    let G := additiveAExtendedEndpointGraph C A hA
    let f := additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
      (additiveAExtendedOriginalInputExpression C Fin.elim0)
    let value := fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A
      (additiveAFirstEndpoint S) (x, K.input x)
    match terminal_transfer_state_graph_concrete_calls G
        (additiveAExtendedEndpointPartials C Fin.elim0 A)
        (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
        (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
        U hsub value sequence f Tflat Pflat Eflat eflat hbaseT hbranch hamb hE hPadm jflat hreg hid
        hsrc hregimes with
    | ⟨Ts, P', E', H', jet, hP', hsrcS, hbaseS, hbranchS, hambS, hEs, hPs, hHregS, hHs, hvalueS,
        hjetreg, hjeteval, hcohort, hregimesS⟩ =>
      ⟨Ts, P', E', H', jet,
        (by rw [hP']; exact state_of_flattened (a := a) Q (by rw [hflat]; rfl)),
        hsrcS, hbaseS, hbranchS, hambS, hEs, hPs, hHregS, hHs, hvalueS, hjetreg, hjeteval, hcohort,
        hregimesS⟩

theorem additiveA_first_large_transfer_middle (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hsource : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n))) :
    ∃ P' : FlatFamily a ((3 + 2) + residualBase b.spec),
      (fun j => terminalExtendCall (a := a)
          (d := (((3 + 2) + residualBase b.spec) + 1)) 1
        (terminalExtendCall (a := a) (d := (3 + 2) + residualBase b.spec) 1 (P' j))) =
        middleResidualCall (a := a) Q ∧
      ∀ j, PrimitiveLibraryConcretePlanSources
        (terminalExtendCall (a := a) (d := (((3 + 2) + residualBase b.spec) + 1)) 1
          (terminalExtendCall (a := a) (d := (3 + 2) + residualBase b.spec) 1 (P' j))).primitive.library := by
  obtain ⟨P', hstate, _, hsrc⟩ := additiveA_first_large_transfer_state C b B Q hQ A hA D op U hU hsub hop
    hsource sequence hbase room
  refine ⟨P', middleResidualCall_of_state (a := a) Q hstate,
    fun j => concretePlan_extendCall 1 (terminalExtendCall 1 (P' j)) (hsrc j)⟩

theorem additiveA_first_large_transfer_packed (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    {Sm : AdditiveASpec} (Qm : AdditiveAMiddleSource Sm)
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls (middleResidualCall (a := a) Q) Qm.call j).primitive.library :=
  middlePacked_concrete Q hQ Qm hQm

end Hilbert16.RawPackets
