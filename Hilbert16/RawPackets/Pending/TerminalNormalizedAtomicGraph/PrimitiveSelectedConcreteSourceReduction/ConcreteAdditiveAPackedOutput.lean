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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRoomTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFirstLargeMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddlePackedReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceOutputStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Packed output expressions for the middle residual call

The middle-argument graph appends the middle source and then records that
source output as one state coordinate. The resulting calls are the finite
packed family, and each keeps its concrete plan.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs
open scoped Topology

abbrev additiveAMiddleCallDimension {S : AdditiveASpec} (Q : AdditiveAMiddleSource S) : ℕ :=
  Hilbert16.BoxKernels.addDim S.slow.count S.ordinaryDimension

def additiveAPackedMiddleCount {S : AdditiveASpec}
    (η₀ : Space S.ordinaryDimension) (slack : ℝ) (hslack : slack < S.parameterRadius)
    (hcenter : ‖η₀ - S.parameterCenter‖ ≤ slack) : ℕ :=
  Hilbert16.BoxKernels.addDim
    (additiveARecenteredSpec S η₀ slack hslack hcenter).slow.count
    (additiveARecenteredSpec S η₀ slack hslack hcenter).ordinaryDimension

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {center : Space (S.ordinaryDimension + S.slow.count + 2)}
  (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
  (Q : StableResidualSource B)

theorem additiveA_first_large_transfer_packed_output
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
        (x, K.input x)) ∈ Qm.room.kernel.domain)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (roomM : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n)
        ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
          (sequence n, K.input (sequence n))))) :
    ∃ (packed : Fin (1 + 1) → PrimitiveCall
        (a + ((((((3 + 2) + residualBase b.spec) + 1) + 1) + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1)))
      (F : RegularGraph a ((((((3 + 2) + residualBase b.spec) + 1) + 1) + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1))
      (E : Fin ((((((3 + 2) + residualBase b.spec) + 1) + 1) + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1) →
        TerminalExpression packed)
      (H : Fin a → Fin ((((((3 + 2) + residualBase b.spec) + 1) + 1) + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1) →
        TerminalExpression packed)
      (jet : List (Fin a) → TerminalExpression packed),
      packed = finitePackedCalls (middleResidualCall (a := a) Q) Qm.call ∧
      F.base = U ∧
      True ∧
      True ∧
      (∀ z ∈ F.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = F.equation z j) ∧
      (∀ z ∈ F.ambient, ∀ j,
        (packed j).arguments z ∈
          (packed j).primitive.kernel.domain) ∧
      (∀ z ∈ F.ambient, ∀ i j, (H i j).RegularAt z) ∧
      (∀ x ∈ F.base, ∀ i j, (H i j).eval (Fin.append x (F.branch x)) =
        fderiv ℝ F.branch x (Pi.single i 1) j) ∧
      (∀ x ∈ F.base,
        lastBlockCLM (((((3 + 2) + residualBase b.spec) + 1) + 1) + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) 1
          (F.branch x) 0 =
        Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
          ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
            (x, K.input x)))) ∧
      True ∧
      True ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime
        (packed j)
        (fun n => Fin.append (sequence n) (F.branch (sequence n))))) ∧
      (∀ x, (fun j => (Fin.append x (F.branch x))
        (additiveALastOriginalEmbedding a (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)
          (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) =
        Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) ∧
      (∀ z ∈ F.ambient, (fun j => z
        (additiveALastOriginalEmbedding a (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)
          (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) ∧
      ∀ j, PrimitiveLibraryConcretePlanSources
        (packed j).primitive.library := by
  obtain ⟨R, Pmid, Em, Hm, args, _, hfam, _, hbaseR, hbranchR, hambR, hEm, hPm, hHregM, hHm, _, _, _,
      hargreg, hargdom, hargs, _, _, hcohort, hregimesM⟩ :=
    additiveA_first_large_transfer_middle_graph C b B Q hQ A hA D op U hU hsub hop hendpoint
      sequence hbase room Qm hmiddle
  let value := fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A
    (additiveAFirstEndpoint S) (x, K.input x)
  let outv := fun x => Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x (value x))
  have heq : (fun n => additiveAMiddleArguments C Qm A (sequence n) (value (sequence n))) =ᶠ[atTop]
      (fun n j => (args j).eval (Fin.append (sequence n) (R.branch (sequence n)))) := by
    filter_upwards [htail] with n hn
    exact (hargs _ hn).symm
  let newRoom := additiveAMiddleRoomOfEventuallyEq Qm _ _ heq roomM
  have hcall := terminal_source_call_graph R Pmid Qm.call Em hEm hPm Hm hHregM
      (fun x hx => hHm x (by rwa [← hbaseR])) args hargreg
      (fun x hx => hargdom _ (R.tied x hx).1) outv
      (fun x hx => by
        change Qm.room.kernel.transfer (fun j => (args j).eval (Fin.append x (R.branch x))) = _
        exact congrArg (fun z => Qm.room.kernel.transfer z) (hargs x (by rwa [← hbaseR])))
      sequence hcohort hQm.cohortSources hregimesM ⟨.large newRoom⟩
  have hout := terminal_source_output_state_graph R Pmid Qm.call args outv sequence hcall
  obtain ⟨Tsrc, _, _, _, hTsrcBase, hTbranch, hTamb, _, _, _, _, _, _, _, _, _, state⟩ := hout
  obtain ⟨F, E, H, jet, hbase, hbranch, hamb, hE, hAdmit, hHreg, hH, hlast, _, _, _,
      hregimes⟩ := state
  let r := ((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1
  let f := additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  let t := ((((3 + 2) + r) + 1) + 1)
  let d := t + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)
  have hFproject (x : Space a) : terminalExtensionOldProjection a d 1 (Fin.append x (F.branch x)) =
      Fin.append x (Tsrc.branch x) :=
    (congrArg (fun w : Space (d + 1) => terminalExtensionOldProjection a d 1 (Fin.append x w))
      (hbranch x)).trans (terminalExtensionOldProjection_append x (Tsrc.branch x) _)
  have hTproject (x : Space a) :
      terminalExtensionOldProjection a t (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) (Fin.append x (Tsrc.branch x)) =
        Fin.append x (R.branch x) :=
    (congrArg (fun w : Space (t + (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) =>
        terminalExtensionOldProjection a t (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) (Fin.append x w)) (hTbranch x)).trans
      (terminalExtensionOldProjection_append x (R.branch x)
        (fun j : Fin (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) => (args j).eval (Fin.append x (R.branch x))))
  have hproj (x : Space a) : (fun j => (Fin.append x (F.branch x))
        (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x) := by
    refine (additiveALastOriginalEmbedding_projection _).trans ?_
    refine (congrArg (additiveAMiddleOriginalProjection (a := a) r)
      ((congrArg (terminalExtensionOldProjection a t (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) (hFproject x)).trans
        (hTproject x))).trans ?_
    exact additiveAMiddleOriginalProjection_branch C A hA R f hbranchR x
  have hambient (z : Space (a + (d + 1))) (hz : z ∈ F.ambient) :
      (fun j => z (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) ∈
        (additiveAExtendedEndpointGraph C A hA).ambient := by
    have hold := (hambR _ (hTamb _ (hamb z hz)).1).1
    exact (additiveALastOriginalEmbedding_projection z).symm ▸ hold
  subst hfam
  let packed := finitePackedCalls (middleResidualCall (a := a) Q) Qm.call
  have hbaseU : F.base = U := hbase.trans (hTsrcBase.trans hbaseR)
  have hHF : ∀ x ∈ F.base, ∀ i j, (H i j).eval (Fin.append x (F.branch x)) =
      fderiv ℝ F.branch x (Pi.single i 1) j := by
    intro x hx i j
    exact hH x (by rwa [← hbase]) i j
  have hlastF : ∀ x ∈ F.base, lastBlockCLM d 1 (F.branch x) 0 = outv x := by
    intro x hx
    exact hlast x (by rwa [← hbase])
  exact ⟨packed, F, E, H, jet, rfl, hbaseU, trivial, trivial, hE, hAdmit, hHreg, hHF, hlastF, trivial,
    trivial, hregimes, hproj, hambient, middlePacked_concrete Q hQ Qm hQm⟩

theorem additiveA_large_first_composed_middle
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (P : Bool → AdditiveAEndpointPiece S)
    (hP : P (additiveAFirstEndpoint S) = .large center b B Q D op) (x : Space a) :
    Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
        ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
          (x, K.input x))) =
      additiveAComposedMiddle C Qm A P x := by
  unfold additiveAComposedMiddle
  unfold additiveAComposedMiddleArguments
  unfold additiveAComposedEntry
  rw [hP]

theorem additiveA_last_piece_transfer
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (P : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hP : ∀ right, (P right).Realizes C A right sequence)
    {x : Space a} (hx : x ∈ additiveACompositionDomain C Qm A P) :
    (P (!additiveAFirstEndpoint S)).value C A (!additiveAFirstEndpoint S)
        (x, additiveAComposedMiddle C Qm A P x) =
      K.transfer x := by
  simpa [additiveAComposedTransfer] using
    (additiveA_full_composition C Qm A hA P sequence hP hx).2.2.2

theorem additiveA_finite_last_expression_transfer
    {D calls : ℕ}
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite op)
    (P : Fin calls → PrimitiveCall D) (ι : Fin (a + (3 + 2)) ↪ Fin D)
    (v : TerminalExpression P) {z : Space D} {x : Space a}
    (hx : x ∈ additiveACompositionDomain C Qm A pieces)
    (hproj : (fun j => z (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hv : v.eval z = additiveAComposedMiddle C Qm A pieces x) :
    (TerminalExpression.analytic (a := S.ordinaryDimension + S.slow.count + 3 + 1) op
        (additiveAProjectedEndpointFinite C P ι A (!additiveAFirstEndpoint S) v)).eval z =
      K.transfer x := by
  have hcut : x ∈ additiveAMiddleCutDomain C A := hx.1.1
  change op.value (fun j =>
      (additiveAProjectedEndpointFinite C P ι A (!additiveAFirstEndpoint S) v j).eval z) = _
  rw [additiveAProjectedEndpointFinite_eval C P ι A hA (!additiveAFirstEndpoint S) hcut hproj v, hv]
  have htrans := additiveA_last_piece_transfer C Qm A hA pieces sequence hpieces hx
  rw [← htrans, hlast]
  rfl

theorem additiveA_packed_finite_last_value
    {d calls : ℕ}
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (opFast : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (pieces : Bool → AdditiveAEndpointPiece S)
    (hfirst : pieces (additiveAFirstEndpoint S) = .large center b B Q D opFast)
    (sequence : ℕ → Space a) (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite op)
    (F : RegularGraph a (d + 1)) (P : Fin calls → PrimitiveCall (a + (d + 1)))
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + (d + 1)))
    (hcoord : ∀ x ∈ F.base, lastBlockCLM d 1 (F.branch x) 0 =
      Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
        ((AdditiveAEndpointPiece.large center b B Q D opFast).value C A
          (additiveAFirstEndpoint S) (x, K.input x))))
    (hproj : ∀ x, (fun j => (Fin.append x (F.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hcomp : F.base ⊆ additiveACompositionDomain C Qm A pieces) {x : Space a}
    (hx : x ∈ F.base) :
    (TerminalExpression.analytic (a := S.ordinaryDimension + S.slow.count + 3 + 1) op
        (additiveAProjectedEndpointFinite C P ι A
        (!additiveAFirstEndpoint S) (terminalStateCoordinate P (0 : Fin 1)))).eval
      (Fin.append x (F.branch x)) = K.transfer x := by
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  have hv : v.eval (Fin.append x (F.branch x)) = additiveAComposedMiddle C Qm A pieces x := by
    have hmiddle : v.eval (Fin.append x (F.branch x)) =
        Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
          ((AdditiveAEndpointPiece.large center b B Q D opFast).value C A
            (additiveAFirstEndpoint S) (x, K.input x))) := by
      rw [terminalStateCoordinate_eval]
      simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply,
        terminal_lastBlock_append] using hcoord x hx
    exact hmiddle.trans (additiveA_large_first_composed_middle C b B Q Qm A D opFast pieces hfirst x)
  exact additiveA_finite_last_expression_transfer C Qm A hA pieces sequence hpieces op hlast P ι v
    (hcomp hx) (hproj x) hv

theorem additiveA_packed_last_arguments {d calls : ℕ} (A : ℝ) (hA : 1 < A) (right : Bool)
    (piece : AdditiveAEndpointPiece S) (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + d))
    (hamb : ∀ z ∈ G.ambient, (fun j => z (ι j)) ∈
      (additiveAExtendedEndpointGraph C A hA).ambient)
    (hproj : ∀ x, (fun j => (Fin.append x (G.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hcut : G.base ⊆ additiveAMiddleCutDomain C A) (v : TerminalExpression P)
    (hv : ∀ z ∈ G.ambient, v.RegularAt z) (value : Space a → ℝ)
    (hvalue : ∀ x ∈ G.base, v.eval (Fin.append x (G.branch x)) = value x)
    (hdom : ∀ x ∈ G.base, (x, value x) ∈ piece.domain C A right) :
    LastEndpointArgumentData C A right piece G P H ι v value :=
  additiveA_last_endpoint_arguments C A hA right piece G P H hHreg hH
    ι hamb hproj hcut v hv value hvalue hdom

end Hilbert16.RawPackets
