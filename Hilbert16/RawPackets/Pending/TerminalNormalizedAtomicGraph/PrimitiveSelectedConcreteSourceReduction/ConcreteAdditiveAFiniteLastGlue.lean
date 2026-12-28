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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteLastReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveALargeLastReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite last piece from the packed additive graph

The packed state coordinate is the composed middle. The last finite piece
is admitted on that coordinate, and the outer linear clock is the large
boundary direction.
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
  {center : Space (S.ordinaryDimension + S.slow.count + 2)}
  (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
  (Q : StableResidualSource B)

include cohortSources in
theorem additiveA_finite_last_from_packed_graph_with_sources {d0 bdim calls : ℕ}
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (opFast : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (pieces : Bool → AdditiveAEndpointPiece S)
    (hfirst : pieces (additiveAFirstEndpoint S) = .large center b B Q D opFast)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite op)
    (sequence : ℕ → Space a) (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (earlier : Fin calls → PrimitiveCall (a + d0)) (source : PrimitiveCall bdim)
    (hold : ∀ j, planSource (earlier j).primitive.library)
    (hnew : planSource source.primitive.library)
    (G : RegularGraph a ((d0 + bdim) + 1))
    (H : Fin a → Fin ((d0 + bdim) + 1) → TerminalExpression (finitePackedCalls earlier source))
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (E : Fin ((d0 + bdim) + 1) → TerminalExpression (finitePackedCalls earlier source))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j, ((finitePackedCalls earlier source) j).arguments z ∈
      ((finitePackedCalls earlier source) j).primitive.kernel.domain)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + ((d0 + bdim) + 1)))
    (hcoord : ∀ x ∈ G.base, lastBlockCLM (d0 + bdim) 1 (G.branch x) 0 =
      Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
        ((AdditiveAEndpointPiece.large center b B Q D opFast).value C A
          (additiveAFirstEndpoint S) (x, K.input x))))
    (hproj : ∀ x, (fun j => (Fin.append x (G.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hamb : ∀ z ∈ G.ambient, (fun j => z (ι j)) ∈
      (additiveAExtendedEndpointGraph C A hA).ambient)
    (hcomp : G.base ⊆ additiveACompositionDomain C Qm A pieces)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls earlier source j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ G.base)
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  let P := finitePackedCalls earlier source
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  let value := fun x => additiveAComposedMiddle C Qm A pieces x
  have hcoordEval (x : Space a) (hx : x ∈ G.base) :
      v.eval (Fin.append x (G.branch x)) = value x := by
    have hmiddle : v.eval (Fin.append x (G.branch x)) =
        Qm.room.kernel.transfer (additiveAMiddleArguments C Qm A x
          ((AdditiveAEndpointPiece.large center b B Q D opFast).value C A
            (additiveAFirstEndpoint S) (x, K.input x))) := by
      rw [terminalStateCoordinate_eval]
      simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply,
        terminal_lastBlock_append] using hcoord x hx
    exact hmiddle.trans (additiveA_large_first_composed_middle C b B Q Qm A D opFast pieces hfirst x)
  have hdom (x : Space a) (hx : x ∈ G.base) :
      (x, value x) ∈ (pieces (!additiveAFirstEndpoint S)).domain C A
        (!additiveAFirstEndpoint S) := by
    have hxC := hcomp hx
    have hstate := (additiveAEndpointActionState_ordered C A hA hxC.1.1).2.2.1
    have hmid := (additiveA_full_composition C Qm A hA pieces sequence hpieces hxC).2.2.1
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hxC (!additiveAFirstEndpoint S)
    rw [hstate, ← hmid] at hd
    exact hd
  have hcut : G.base ⊆ additiveAMiddleCutDomain C A := fun x hx => (hcomp hx).1.1
  have data := additiveA_packed_last_arguments C A hA (!additiveAFirstEndpoint S) (.finite op) G P H
    hHreg hH ι hamb hproj hcut v
    (fun _ _ => trivial) value hcoordEval
    (fun x hx => by rw [← hlast]; exact hdom x hx)
  have htransfer (x : Space a) (hx : x ∈ G.base) :
      op.value (additiveAEndpointFiniteStateArguments C A (!additiveAFirstEndpoint S)
        (x, value x)) = K.transfer x := by
    have htr := additiveA_last_piece_transfer C Qm A hA pieces sequence hpieces (hcomp hx)
    rw [hlast] at htr
    simpa [AdditiveAEndpointPiece.value] using htr
  have hkernel : G.base ⊆ K.domain := fun x hx => (hcomp hx).1.1.1
  exact additiveA_finite_last_reduction_with_sources planSource cohortSources C earlier source hold hnew A hA
    (!additiveAFirstEndpoint S) op G H hHreg hH
    ι v value data E hE hAdmit htransfer
    sequence regimes htail hkernel (additiveA_outer_linear C) houter words

theorem additiveA_finite_last_from_packed_graph :
    type_of% (@additiveA_finite_last_from_packed_graph_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)) :=
  @additiveA_finite_last_from_packed_graph_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources)

theorem additiveA_finite_last_forward_from_packed_graph :
    type_of% (@additiveA_finite_last_from_packed_graph_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)) :=
  @additiveA_finite_last_from_packed_graph_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources)

include cohortSources concretePlans in
theorem additiveA_large_first_finite_last_reduction_with_sources
    (hQ : planSource Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (opFast : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈
      Metric.ball opFast.center opFast.radius)
    (hendpoint : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S)
      D opFast x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hmem : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D opFast
        (sequence n)))
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (hmiddle : ∀ x ∈ U, additiveAMiddleArguments C Qm A x
      ((AdditiveAEndpointPiece.large center b B Q D opFast).value C A (additiveAFirstEndpoint S)
        (x, K.input x)) ∈ Qm.room.kernel.domain)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (roomM : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n)
        ((AdditiveAEndpointPiece.large center b B Q D opFast).value C A (additiveAFirstEndpoint S)
          (sequence n, K.input (sequence n)))))
    (pieces : Bool → AdditiveAEndpointPiece S)
    (hfirst : pieces (additiveAFirstEndpoint S) = .large center b B Q D opFast)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite op)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (hcomp : U ⊆ additiveACompositionDomain C Qm A pieces)
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨_, F, E, H, _, hfam, hbase, _, _, hE, hAdmit, hHreg, hH, hcoord, _, _, hregimes, hproj,
      hambient, _⟩ :=
    additiveA_first_large_transfer_packed_output C b B Q (concretePlans hQ) A hA D opFast U hU hsub hop hendpoint
      sequence hmem room Qm (concretePlans hQm) hmiddle htail roomM
  have htailF : ∀ᶠ n in atTop, sequence n ∈ F.base := by simpa [hbase] using htail
  have hcompF : F.base ⊆ additiveACompositionDomain C Qm A pieces := by
    rw [hbase]
    exact hcomp
  subst hfam
  exact additiveA_finite_last_from_packed_graph_with_sources planSource cohortSources C b B Q Qm A hA D opFast pieces hfirst op hlast
    sequence hpieces (middleResidualCall (a := a) Q) Qm.call (fun _ => hQ)
    hQm F H hHreg hH E hE hAdmit
    (additiveALastOriginalEmbedding a (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)
      (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension))
    hcoord hproj hambient hcompF hregimes
    htailF houter words

theorem additiveA_large_first_finite_last_reduction :
    type_of% (@additiveA_large_first_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)) :=
  @additiveA_large_first_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)

theorem additiveA_large_first_finite_last_forward_reduction :
    type_of% (@additiveA_large_first_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)) :=
  @additiveA_large_first_finite_last_reduction_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)

include cohortSources concretePlans in
theorem additiveA_large_first_finite_last_from_realizes_with_sources
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (hQ : planSource Q.library)
    (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (pieces : Bool → AdditiveAEndpointPiece S)
    (hfirst : pieces (additiveAFirstEndpoint S) = .large center b B Q D op)
    (opLast : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite opLast)
    (sequence : ℕ → Space a) (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (hadmitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Qm A pieces)
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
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
  let roomM := additiveAMiddleRoomOfEventuallyEq Qm _ _ heq room
  exact additiveA_large_first_finite_last_reduction_with_sources planSource cohortSources concretePlans C b B Q hQ A hA D op U
    (additiveACompositionDomain_open C Qm A hA pieces) (fun x hx => hx.1.1) hop hendpoint sequence
    hadmitted roomE Qm hQm hmiddle htail roomM pieces hfirst opLast hlast hpieces
    (fun _ hx => hx) houter words

theorem additiveA_large_first_finite_last_from_realizes :
    type_of% (@additiveA_large_first_finite_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)) :=
  @additiveA_large_first_finite_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)

theorem additiveA_large_first_finite_last_forward_from_realizes :
    type_of% (@additiveA_large_first_finite_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)) :=
  @additiveA_large_first_finite_last_from_realizes_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)

end Hilbert16.RawPackets
