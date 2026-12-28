import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstFiniteTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLocalTransferCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceOutputStateGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # A finite first endpoint is the composed entry

There is no residual call before the middle source. The finite operation
value is the entry that the middle arguments consume.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveA_finite_first_composed_entry (A : ℝ) (pieces : Bool → AdditiveAEndpointPiece S)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite op) (x : Space a) :
    (AdditiveAEndpointPiece.finite op).value C A (additiveAFirstEndpoint S) (x, K.input x) =
      additiveAComposedEntry C A pieces x := by
  unfold additiveAComposedEntry
  rw [hfirst]

theorem additiveA_finite_first_transfer_on_composition
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite op)
    (sequence : ℕ → Space a) :
    TerminalLocalTransferGraph (additiveAExtendedEndpointGraph C A hA)
      (additiveACompositionDomain C Qm A pieces) (additiveAComposedEntry C A pieces) sequence := by
  let U := additiveACompositionDomain C Qm A pieces
  have hop : ∀ x ∈ U, additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius := by
    intro x hx
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hx (additiveAFirstEndpoint S)
    rw [hfirst] at hd
    rw [← additiveAEndpointFiniteStateArguments_original C A (additiveAFirstEndpoint S) x]
    exact hd.2
  have hgraph := additiveA_first_finite_transfer_graph C A hA op U
    (additiveACompositionDomain_open C Qm A hA pieces) (fun x hx => hx.1.1) hop sequence
  have hentry : (fun x => (AdditiveAEndpointPiece.finite op).value C A (additiveAFirstEndpoint S)
      (x, K.input x)) = additiveAComposedEntry C A pieces := by
    funext x
    exact additiveA_finite_first_composed_entry C A pieces op hfirst x
  simpa [hentry] using hgraph

theorem additiveA_finite_first_middle_call
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite op)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (full : AdditiveAFullCompositionAt C Qm A sequence)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n)))) :
    AdditiveAMiddleCallGraphAt C Qm A hA sequence := by
  have _ := additiveA_finite_first_transfer_on_composition C Qm A hA pieces op hfirst sequence
  exact additiveA_middle_call_graph_from_argument_graph C Qm A hA sequence
    (additiveA_middle_argument_graph_from_first_state C Qm A hA sequence
      (additiveA_first_state_graph_from_transfer C Qm A hA sequence
        (additiveA_first_transfer_graph_from_composition C Qm A hA sequence hbase full)))
    hQm.cohortSources room

theorem additiveA_finite_first_zero_calls (A : ℝ) (hA : 1 < A)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (sequence : ℕ → Space a) :
    ∃ r : ℕ, ∃ G : RegularGraph a ((3 + 2) + r),
      ∃ P : Fin 0 → PrimitiveCall (a + ((3 + 2) + r)), P = Fin.elim0 ∧ G.base = U := by
  let G0 := additiveAExtendedEndpointGraph C A hA
  have hGsub : U ⊆ G0.base := hsub
  let r := S.ordinaryDimension + S.slow.count + 3 + 1
  let f := additiveAExtendedEndpointFiniteExpressions C Fin.elim0 A (additiveAFirstEndpoint S)
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  have hf (x : Space a) (hx : x ∈ U) : ∀ j, (f j).RegularAt (Fin.append x (G0.branch x)) :=
    additiveAExtendedEndpointFiniteExpressions_regular C Fin.elim0 A hA _ _ (G0.tied x (hGsub hx)).1
      (additiveAExtendedOriginalInputExpression_regular C Fin.elim0 _)
  let P0 : Fin 0 → PrimitiveCall ((a + (3 + 2)) + r) := Fin.elim0
  let e : TerminalExpression P0 := .analytic r op (fun j => .coordinate (j.natAdd (a + (3 + 2))))
  let V := terminalExtensionNewProjection a (3 + 2) r ⁻¹' Metric.ball op.center op.radius
  have hV : IsOpen V := Metric.isOpen_ball.preimage (terminalExtensionNewProjection a (3 + 2) r).continuous
  have htied (x : Space a) (hx : x ∈ U) :
      Fin.append x ((terminalLocalGraphExtension G0 f U hU hGsub hf).branch x) ∈ V := by
    change terminalExtensionNewProjection a (3 + 2) r _ ∈ Metric.ball op.center op.radius
    rw [terminalLocalGraphExtension_branch, terminalExtensionNewProjection_append]
    change (fun j => (f j).eval (Fin.append x (G0.branch x))) ∈ Metric.ball op.center op.radius
    rw [additiveAFirstEndpointFiniteExpressions_eval C Fin.elim0 A hA (hsub hx)]
    exact hop x hx
  obtain ⟨T, P', _, _, _, hP', _, hbase, _⟩ :=
    terminal_local_transfer_graph_concrete_calls G0 (additiveAExtendedEndpointEquations C A)
      (fun z hz => additiveAExtendedEndpointEquations_finite C A hA z hz)
      (additiveAExtendedEndpointPartials C Fin.elim0 A)
      (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
      (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
      f U hU hGsub hf V hV htied P0 e
      (by
        intro z hz
        refine ⟨fun _ => trivial, ?_⟩
        change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈
          Metric.ball op.center op.radius
        rw [terminalFlattenCoordinates_last]
        exact hz.2)
      (fun _ _ j => Fin.elim0 j)
      (fun x => (AdditiveAEndpointPiece.finite op).value C A (additiveAFirstEndpoint S) (x, K.input x))
      (by
        intro x hx
        change op.value (fun j => (terminalGraphLift f (terminalBranchLift G0.branch x))
          (j.natAdd (a + (3 + 2)))) = _
        simp only [terminalGraphLift, Fin.append_right]
        change op.value (fun j => (f j).eval (Fin.append x (G0.branch x))) = _
        rw [additiveAExtendedEndpointFiniteExpressions_eval C Fin.elim0 A hA _ _ (hsub hx),
          additiveAExtendedOriginalInputExpression_eval C Fin.elim0 A hA (hsub hx)]
        rfl)
      sequence (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  have hzero : P' = Fin.elim0 := by
    rw [hP']
    funext j
    exact Fin.elim0 j
  exact ⟨r, T, P', hzero, hbase⟩

theorem additiveA_empty_family_eq {d0 : ℕ} (earlier : Fin 0 → PrimitiveCall (a + d0)) :
    earlier = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

theorem additiveA_finite_first_large_packed
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    {d0 : ℕ} (earlier : Fin 0 → PrimitiveCall (a + d0)) :
    largePackedCalls earlier Qm.call = terminalAppendedCallFamily
      (Fin.elim0 : Fin 0 → PrimitiveCall (a + d0)) Qm.call := by
  rw [show earlier = Fin.elim0 from additiveA_empty_family_eq earlier]
  unfold largePackedCalls
  rfl

theorem additiveA_finite_first_finite_packed
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    {d0 : ℕ} (earlier : Fin 0 → PrimitiveCall (a + d0)) :
    finitePackedCalls earlier Qm.call = finitePackedCalls
      (Fin.elim0 : Fin 0 → PrimitiveCall (a + d0)) Qm.call := by
  rw [additiveA_empty_family_eq earlier]

theorem additiveA_finite_first_middle_plan
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library) {d : ℕ}
    (earlier : Fin 0 → PrimitiveCall (a + d)) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls earlier Qm.call j).primitive.library :=
  finite_branch_packed_plan earlier Qm.call (empty_earlier_plan earlier)
    (concretePlan_middleCall Qm hQm)

theorem additiveA_finite_first_elim_plan
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library) {d : ℕ} :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + d)) Qm.call j).primitive.library :=
  additiveA_finite_first_middle_plan C Qm hQm Fin.elim0

theorem additiveA_finite_first_middle_elim
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite op)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (full : AdditiveAFullCompositionAt C Qm A sequence)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n)))) :
    AdditiveAMiddleCallGraphAt C Qm A hA sequence ∧
      ∀ j, PrimitiveLibraryConcretePlanSources
        (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a +
          ((3 + 2) + (S.ordinaryDimension + S.slow.count + 3 + 1)))) Qm.call j).primitive.library := by
  exact ⟨additiveA_finite_first_middle_call C Qm hQm A hA pieces op hfirst sequence hbase full room,
    additiveA_finite_first_elim_plan C Qm hQm⟩

theorem additiveA_finite_first_source_graph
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
    AdditiveAMiddleCallGraphAt C Qm A hA sequence :=
  (additiveA_finite_first_middle_elim C Qm hQm A hA pieces₀ op hfirst sequence hbase full room).1

theorem additiveA_finite_first_output_state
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
    ∃ pieces : Bool → AdditiveAEndpointPiece S,
      ∀ right, (pieces right).Realizes C A right sequence := by
  obtain ⟨pieces, hReal, _, _, _, _, _⟩ :=
    additiveA_finite_first_source_graph C Qm hQm A hA pieces₀ op hfirst sequence hbase full room
  exact ⟨pieces, hReal⟩

theorem additiveA_finite_first_output_calls
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    {d0 : ℕ} (earlier : Fin 0 → PrimitiveCall (a + d0)) :
    (fun j => terminalExtendCall 1 (terminalAppendedCallFamily earlier Qm.call j)) =
      finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + d0)) Qm.call := by
  rw [additiveA_empty_family_eq earlier]
  exact (finitePackedCalls_eq _ _).symm

theorem additiveA_finite_first_kernel_value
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
    ∃ pieces : Bool → AdditiveAEndpointPiece S,
      (∀ right, (pieces right).Realizes C A right sequence) ∧
        ∀ x, x ∈ additiveACompositionDomain C Qm A pieces →
          (pieces (!additiveAFirstEndpoint S)).value C A (!additiveAFirstEndpoint S)
            (x, additiveAComposedMiddle C Qm A pieces x) = K.transfer x := by
  obtain ⟨pieces, hReal⟩ :=
    additiveA_finite_first_output_state C Qm hQm A hA pieces₀ op hfirst sequence hbase full room
  exact ⟨pieces, hReal, fun x hx =>
    additiveA_last_piece_transfer C Qm A hA pieces sequence hReal hx⟩

end Hilbert16.RawPackets
