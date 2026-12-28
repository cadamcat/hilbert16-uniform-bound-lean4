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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFirstLargeTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddleArgumentCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddlePackedReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteResidualFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plans on the first large middle-argument graph

The state graph of the flattened residual call extends by one coordinate.
That extension is the middle-argument call, and it keeps the residual plan.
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

theorem additiveA_first_large_transfer_middle_graph
    (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hendpoint : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n)))
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hmiddle : ∀ x ∈ U, additiveAMiddleArguments C Qm A x
      ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
        (x, K.input x)) ∈ Qm.room.kernel.domain) :
    ∃ (R : RegularGraph a ((((3 + 2) + residualBase b.spec) + 1) + 1))
      (P' : FlatFamily a ((((3 + 2) + residualBase b.spec) + 1) + 1))
      (E' : Fin ((((3 + 2) + residualBase b.spec) + 1) + 1) → TerminalExpression P')
      (H' : Fin a → Fin ((((3 + 2) + residualBase b.spec) + 1) + 1) → TerminalExpression P')
      (args : Fin Qm.call.argumentCount → TerminalExpression P')
      (jet : List (Fin a) → Fin Qm.call.argumentCount → TerminalExpression P'),
      P' = middleResidualCall (a := a) Q ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (P' j).primitive.library) ∧
      R.base = U ∧
      (∀ x, firstBlockCLM ((3 + 2) + residualBase b.spec) 1
        (firstBlockCLM (((3 + 2) + residualBase b.spec) + 1) 1 (R.branch x)) =
        Fin.append ((additiveAExtendedEndpointGraph C A hA).branch x)
          (terminalExplicitBranch
            (additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
              (additiveAExtendedOriginalInputExpression C Fin.elim0))
            (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))) ∧
      (∀ z ∈ R.ambient, additiveAMiddleOriginalProjection (a := a) (residualBase b.spec) z ∈
        (additiveAExtendedEndpointGraph C A hA).ambient ∧
        ∀ j, (additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
          (additiveAExtendedOriginalInputExpression C Fin.elim0) j).RegularAt
          (additiveAMiddleOriginalProjection (a := a) (residualBase b.spec) z)) ∧
      (∀ z ∈ R.ambient, ∀ j, (E' j).RegularAt z ∧ (E' j).eval z = R.equation z j) ∧
      (∀ z ∈ R.ambient, ∀ j, (P' j).arguments z ∈ (P' j).primitive.kernel.domain) ∧
      (∀ z ∈ R.ambient, ∀ i j, (H' i j).RegularAt z) ∧
      (∀ x ∈ U, ∀ i j, (H' i j).eval (Fin.append x (R.branch x)) =
        fderiv ℝ R.branch x (Pi.single i 1) j) ∧
      (∀ x ∈ U, lastBlockCLM ((3 + 2) + residualBase b.spec) 1
        (firstBlockCLM (((3 + 2) + residualBase b.spec) + 1) 1 (R.branch x)) 0 =
        (AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
          (x, K.input x)) ∧
      (∀ x, lastBlockCLM (((3 + 2) + residualBase b.spec) + 1) 1 (R.branch x) 0 =
        (additiveAMiddleRatioExpression C A).eval x) ∧
      (∀ z ∈ R.ambient, 0 < terminalExtensionNewProjection a
        ((((3 + 2) + residualBase b.spec) + 1)) 1 z 0) ∧
      (∀ z ∈ R.ambient, ∀ j, (args j).RegularAt z) ∧
      (∀ z ∈ R.ambient, (fun j => (args j).eval z) ∈ Qm.room.kernel.domain) ∧
      (∀ x ∈ U, (fun j => (args j).eval (Fin.append x (R.branch x))) =
        additiveAMiddleArguments C Qm A x
          ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
            (x, K.input x))) ∧
      (∀ z ∈ R.ambient, ∀ word j, (jet word j).RegularAt z) ∧
      (∀ word j x, x ∈ U → (jet word j).eval (Fin.append x (R.branch x)) =
        independentJet word (fun y => additiveAMiddleArguments C Qm A y
          ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
            (y, K.input y)) j) x) ∧
      (∀ j, PrimitiveLibraryChartCohortSources (P' j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (P' j)
        (fun n => Fin.append (sequence n) (R.branch (sequence n)))) := by
  obtain ⟨T, Pstate, Eflat, Hflat, _, hstate, hsrc, hbaseT, hbranch, hamb, hEflat, hPadm, hHreg,
      hHflat, hvalue, _, _, _, hregimes⟩ :=
    additiveA_first_large_transfer_state_graph C b B Q hQ A hA D op U hU hsub hop hendpoint
      sequence hbase room
  let f := additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  let value := fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A
    (additiveAFirstEndpoint S) (x, K.input x)
  obtain ⟨R, Pmid, Em, Hm, args, jet, hmid, hsrcM, hbaseR, hbranchR, hambR, hEm, hPm, hHregM, hHm,
      hvalueR, hratio, hpos, hargreg, hargdom, hargs, hjetreg, hjeteval, hcohort, hregimesM⟩ :=
    additiveA_middle_argument_graph_concrete_calls C Qm A hA U hsub value sequence hmiddle f T
      Pstate Eflat Hflat hbaseT hbranch hamb hEflat hPadm hHreg hHflat hvalue hsrc hregimes
  have hfam : Pmid = middleResidualCall Q := by
    rw [hmid]
    exact middleResidualCall_of_state Q hstate
  exact ⟨R, Pmid, Em, Hm, args, jet, hfam, hsrcM, hbaseR, hbranchR, hambR, hEm, hPm, hHregM, hHm,
    hvalueR, hratio, hpos, hargreg, hargdom, hargs, hjetreg, hjeteval, hcohort, hregimesM⟩

theorem additiveA_first_large_transfer_middle_packed
    (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius)
    (hendpoint : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op
        (sequence n)))
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library)
    (hmiddle : ∀ x ∈ U, additiveAMiddleArguments C Qm A x
      ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
        (x, K.input x)) ∈ Qm.room.kernel.domain) :
    ∃ Pmid : FlatFamily a ((((3 + 2) + residualBase b.spec) + 1) + 1),
      Pmid = middleResidualCall (a := a) Q ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (Pmid j).primitive.library) ∧
      ∀ j, PrimitiveLibraryConcretePlanSources
        (finitePackedCalls (middleResidualCall (a := a) Q) Qm.call j).primitive.library := by
  obtain ⟨T, Pstate, E', H', _, hstate, hsrc, hbaseT, hbranch, hamb, hE, hPadm, hHreg, hH, hvalue,
      _, _, _, hregimes⟩ :=
    additiveA_first_large_transfer_state_graph C b B Q hQ A hA D op U hU hsub hop hendpoint
      sequence hbase room
  let f := additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  let value := fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A
    (additiveAFirstEndpoint S) (x, K.input x)
  obtain ⟨Pmid, hmid, hsrcM⟩ :=
    middleResidual_of_state_family Q C Qm A hA U hsub value sequence hmiddle f T Pstate hstate E' H'
      hbaseT hbranch hamb hE hPadm hHreg hH hvalue hsrc hregimes
  exact ⟨Pmid, hmid, hsrcM, middlePacked_concrete Q hQ Qm hQm⟩

end Hilbert16.RawPackets
