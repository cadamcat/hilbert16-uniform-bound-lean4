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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRoomTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveALargeLastValue
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableEventualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Large last residual appended to the packed graph

The restricted graph supplies the residual arguments. Their source call is
the large packed family, and its value is the kernel transfer.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable
  (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
    RetestablePrimitiveLibrary model → Prop)
  (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
    {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)
  (concretePlans : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
    {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryConcretePlanSources L)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

include cohortSources in
theorem additiveA_large_last_reduction_with_sources {d calls : ℕ}
    (A : ℝ) (hA : 1 < A) (right : Bool)
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    {b₀ : AdditiveAActionStableField S center} {B₀ : StableResidualField b₀.spec center}
    (Qr : StableResidualSource B₀) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (G : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
    (hold : ∀ j, planSource (P j).primitive.library)
    (hnew : planSource Qr.call.primitive.library)
    (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + d))
    (v : TerminalExpression P) (value : Space a → ℝ)
    (data : LastEndpointArgumentData C A right (.large center b₀ B₀ Qr D op) G P H ι v value)
    (hinput : ∀ x ∈ G.base, additiveAEndpointResidualStateArguments C A right D op (x, value x) =
      additiveAEndpointOrdinaryResidualArguments C A right D op x)
    (hK : ∀ x ∈ G.base, Qr.room.kernel.transfer
      (additiveAEndpointOrdinaryResidualArguments C A right D op x) = K.transfer x)
    (sequence : ℕ → Space a) (htail : ∀ᶠ n in atTop, sequence n ∈ G.base)
    (hdom : G.base ⊆ K.domain)
    (room : LargeTerminalCallRoom Qr.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n)))
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨M, hMbase, hMbranch, hMeq, hsub, _, _, _, _, _, _, _, hlarge⟩ := data
  obtain ⟨hr, hadmit, hid, _, _⟩ := hlarge
  let args := additiveAProjectedEndpointResidual C P ι A right D op v
  have hevent : (fun n => additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n)) =ᶠ[atTop]
      (fun n j => (args j).eval (Fin.append (sequence n) (M.branch (sequence n)))) := by
    filter_upwards [htail] with n hn
    exact ((hinput _ hn).symm.trans (hid _ hn).symm)
  let newRoom := stableResidualRoomOfEventuallyEq Qr _ _ hevent room
  have hEL (z : Space (a + d)) (hz : z ∈ M.ambient) :
      ∀ j, (E j).RegularAt z ∧ (E j).eval z = M.equation z j := by
    intro j
    have h := hE z (hsub hz) j
    rw [← hMeq] at h
    exact h
  have hHL (x : Space a) (hx : x ∈ M.base) (i : Fin a) (j : Fin d) :
      (H i j).eval (Fin.append x (M.branch x)) = fderiv ℝ M.branch x (Pi.single i 1) j := by
    rw [hMbranch]
    exact hH x (hMbase ▸ hx) i j
  have hcall := terminal_source_call_graph M P Qr.call E hEL (fun z hz => hP z (hsub hz)) H
      (fun z hz i j => hHreg z (hsub hz) i j) hHL args hr
      (fun x hx => hadmit _ (M.tied x (hMbase ▸ hx)).1)
      (fun x => K.transfer x)
      (fun x hx => by
        have hxG : x ∈ G.base := hMbase ▸ hx
        have hstate : (fun j => (args j).eval (Fin.append x (M.branch x))) =
            additiveAEndpointResidualStateArguments C A right D op (x, value x) := by
          simpa [args] using hid x hxG
        change Qr.room.kernel.transfer (fun j => (args j).eval (Fin.append x (M.branch x))) =
          K.transfer x
        exact (congrArg Qr.room.kernel.transfer (hstate.trans (hinput x hxG))).trans (hK x hxG))
      sequence (fun j => cohortSources (hold j)) (cohortSources hnew)
      (by intro j; simpa [hMbranch] using regimes j) ⟨.large newRoom⟩
  obtain ⟨T, TE, TH, Tjet, hTbase, _, _, hTE, hTadmit, hTHreg, hTH, hTreg, hTvalue, hTjets, _,
      hTregimes⟩ := hcall
  exact large_branch_reduction_with_sources planSource cohortSources K P Qr.call hold hnew G.base hdom sequence htail T TE TH
    (terminalAppendedSourceValue P Qr.call) Tjet (hTbase.trans hMbase) hTE hTadmit hTHreg
    (fun x hx i j => hTH x (hMbase.symm ▸ hx) i j) hTreg
    (fun x hx => hTvalue x (hMbase.symm ▸ hx))
    (fun word x hx => hTjets word x (hMbase.symm ▸ hx))
    hTregimes L large words

theorem additiveA_large_last_concrete_reduction :
    type_of% (@additiveA_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @additiveA_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem additiveA_large_last_forward_reduction :
    type_of% (@additiveA_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @additiveA_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

include cohortSources concretePlans in
theorem additiveA_large_first_large_last_reduction_with_sources
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    (Q : StableResidualSource B) (hQ : planSource Q.library)
    (A : ℝ) (hA : 1 < A) (D₀ : ℝ)
    (opFast : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball opFast.center opFast.radius)
    (hendpoint : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D₀ opFast x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hmem : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D₀ opFast
        (sequence n)))
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (hmiddle : ∀ x ∈ U, additiveAMiddleArguments C Qm A x
      ((AdditiveAEndpointPiece.large center b B Q D₀ opFast).value C A (additiveAFirstEndpoint S)
        (x, K.input x)) ∈ Qm.room.kernel.domain)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (roomM : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n)
        ((AdditiveAEndpointPiece.large center b B Q D₀ opFast).value C A (additiveAFirstEndpoint S)
          (sequence n, K.input (sequence n)))))
    (pieces : Bool → AdditiveAEndpointPiece S)
    (hfirst : pieces (additiveAFirstEndpoint S) = .large center b B Q D₀ opFast)
    {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
    {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
    (Qr : StableResidualSource BL) (DL : ℝ)
    (opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .large centerL bL BL Qr DL opL)
    (hnew : planSource Qr.call.primitive.library)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (hcomp : U ⊆ additiveACompositionDomain C Qm A pieces)
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨P, F, E, H, _, hfam, hbase, _, _, hE, hAdmit, hHreg, hH, hcoord, _, _, hregimes, hproj,
      hambient, _⟩ :=
    additiveA_first_large_transfer_packed_output C b B Q (concretePlans hQ) A hA D₀ opFast U hU hsub hop hendpoint
      sequence hmem room Qm (concretePlans hQm) hmiddle htail roomM
  have hpack : ∀ j, planSource (P j).primitive.library := by
    rw [hfam]
    exact terminalAppendedCallFamily_librarySources planSource
      (middleResidualCall (a := a) Q) Qm.call (fun _ => hQ) hQm
  have htailF : ∀ᶠ n in atTop, sequence n ∈ F.base := by simpa [hbase] using htail
  have hcompF : F.base ⊆ additiveACompositionDomain C Qm A pieces := by
    rw [hbase]
    exact hcomp
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  let value := fun x => additiveAComposedMiddle C Qm A pieces x
  have hcoordEval (x : Space a) (hx : x ∈ F.base) :
      v.eval (Fin.append x (F.branch x)) = value x := by
    have hmiddle : v.eval (Fin.append x (F.branch x)) =
        Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
          ((AdditiveAEndpointPiece.large center b B Q D₀ opFast).value C A
            (additiveAFirstEndpoint S) (x, K.input x))) := by
      rw [terminalStateCoordinate_eval]
      simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply,
        terminal_lastBlock_append] using hcoord x hx
    exact hmiddle.trans (additiveA_large_first_composed_middle C b B Q Qm A D₀ opFast pieces hfirst x)
  have hdom (x : Space a) (hx : x ∈ F.base) :
      (x, value x) ∈ (pieces (!additiveAFirstEndpoint S)).domain C A
        (!additiveAFirstEndpoint S) := by
    have hxC := hcompF hx
    have hstate := (additiveAEndpointActionState_ordered C A hA hxC.1.1).2.2.1
    have hmid := (additiveA_full_composition C Qm A hA pieces sequence hpieces hxC).2.2.1
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hxC (!additiveAFirstEndpoint S)
    rw [hstate, ← hmid] at hd
    exact hd
  let r := ((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1
  have data := additiveA_packed_last_arguments C A hA (!additiveAFirstEndpoint S)
      (.large centerL bL BL Qr DL opL) F P H hHreg hH
      (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) hambient hproj
      (fun x hx => (hcompF hx).1.1) v (fun _ _ => trivial) value hcoordEval
      (fun x hx => by rw [← hlast]; exact hdom x hx)
  have hinput (x : Space a) (hx : x ∈ F.base) :
      additiveAEndpointResidualStateArguments C A (!additiveAFirstEndpoint S) DL opL (x, value x) =
        additiveAEndpointOrdinaryResidualArguments C A (!additiveAFirstEndpoint S) DL opL x := by
    have hxC := hcompF hx
    have hstate := (additiveAEndpointActionState_ordered C A hA hxC.1.1).2.2.1
    have hmid := (additiveA_full_composition C Qm A hA pieces sequence hpieces hxC).2.2.1
    have hjoin : value x = additiveAEndpointActionState C A (!additiveAFirstEndpoint S) x 0 := by
      unfold value
      rw [hmid, ← hstate]
    rw [hjoin]
    exact additiveAEndpointResidualStateArguments_original C A (!additiveAFirstEndpoint S) DL opL x
  have hnorm := (hpieces (!additiveAFirstEndpoint S)).1
  rw [hlast] at hnorm
  obtain ⟨roomL⟩ := hnorm.2.2
  exact additiveA_large_last_reduction_with_sources planSource cohortSources C A hA (!additiveAFirstEndpoint S) Qr DL opL F P
    hpack hnew E hE hAdmit H hHreg hH (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) v
    value data hinput (fun x hx => additiveA_large_last_transfer C Qm A hA pieces sequence hpieces
      hlast (hcompF hx)) sequence htailF (fun x hx => (hcompF hx).1.1.1) roomL hregimes L large words

theorem additiveA_large_first_large_last_reduction :
    type_of% (@additiveA_large_first_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)) :=
  @additiveA_large_first_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)

theorem additiveA_large_first_large_last_forward_reduction :
    type_of% (@additiveA_large_first_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)) :=
  @additiveA_large_first_large_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)

include cohortSources concretePlans in
theorem additiveA_large_first_large_last_from_realizes_with_sources
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    (Q : StableResidualSource B)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (hQ : planSource Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (pieces : Bool → AdditiveAEndpointPiece S)
    (hfirst : pieces (additiveAFirstEndpoint S) = .large center b B Q D op)
    {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
    {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
    (Qr : StableResidualSource BL) (DL : ℝ)
    (opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .large centerL bL BL Qr DL opL)
    (hnew : planSource Qr.call.primitive.library)
    (sequence : ℕ → Space a) (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (hadmitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Qm A pieces)
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  let U := additiveACompositionDomain C Qm A pieces
  have hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball op.center op.radius := by
    intro x hx
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hx (additiveAFirstEndpoint S)
    rw [hfirst] at hd
    rw [← additiveAEndpointFastStateArguments_original C A (additiveAFirstEndpoint S) x]
    exact hd.1.1.2
  have hendpoint : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A
      (additiveAFirstEndpoint S) D op x ∈ Q.room.kernel.domain := by
    intro x hx
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hx (additiveAFirstEndpoint S)
    rw [hfirst] at hd
    rw [← additiveAEndpointResidualStateArguments_original C A (additiveAFirstEndpoint S) D op x]
    exact hd.2
  have hmiddle : ∀ x ∈ U, additiveAMiddleArguments C Qm A x
      ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
        (x, K.input x)) ∈ Qm.room.kernel.domain := by
    intro x hx
    have hentry := (additiveA_full_composition C Qm A hA pieces sequence hpieces hx).1
    unfold additiveAComposedEntry at hentry
    rw [hfirst] at hentry
    rw [hentry]
    exact hx.1.2
  have hnorm := (hpieces (additiveAFirstEndpoint S)).1
  rw [hfirst] at hnorm
  obtain ⟨roomE⟩ := hnorm.2.2
  have heq : (fun n => additiveAMiddleArguments C Qm A (sequence n)
        (additiveAMiddleInput C A (sequence n))) =ᶠ[atTop]
      (fun n => additiveAMiddleArguments C Qm A (sequence n)
        ((AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S)
          (sequence n, K.input (sequence n)))) := by
    filter_upwards [htail] with n hn
    apply congrArg (additiveAMiddleArguments C Qm A (sequence n))
    have hentry := (additiveA_full_composition C Qm A hA pieces sequence hpieces hn).1
    rw [← hentry]
    unfold additiveAComposedEntry
    rw [hfirst]
  exact additiveA_large_first_large_last_reduction_with_sources planSource cohortSources concretePlans C b B Q hQ A hA D op U
    (additiveACompositionDomain_open C Qm A hA pieces) (fun x hx => hx.1.1) hop hendpoint sequence
    hadmitted roomE Qm hQm hmiddle htail (additiveAMiddleRoomOfEventuallyEq Qm _ _ heq room) pieces
    hfirst Qr DL opL hlast hnew hpieces (fun _ hx => hx) L large words

theorem additiveA_large_first_large_last_from_realizes :
    type_of% (@additiveA_large_first_large_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)) :=
  @additiveA_large_first_large_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)

theorem additiveA_large_first_large_last_forward_from_realizes :
    type_of% (@additiveA_large_first_large_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)) :=
  @additiveA_large_first_large_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)

end Hilbert16.RawPackets
