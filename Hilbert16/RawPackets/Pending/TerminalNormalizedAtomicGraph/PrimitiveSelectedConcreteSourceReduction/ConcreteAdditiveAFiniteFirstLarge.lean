import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteFirstOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveALargeLastReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveALargeLastValue
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Large last residual on the finite first output

The finite first output coordinate is the composed middle. The large last
piece appends its residual call there, and that transfer is the kernel.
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

include cohortSources concretePlans in
theorem additiveA_finite_first_large_last_from_output_with_sources
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (opF : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite opF)
    {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
    {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
    (Qr : StableResidualSource BL) (DL : ℝ)
    (opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .large centerL bL BL Qr DL opL)
    (hnew : planSource Qr.call.primitive.library)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Qm A pieces)
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨r, F, E, H, hbase, hE, hAdmit, hHreg, hH, hcoord, hproj, hambient, hregimes, _⟩ :=
    additiveA_finite_first_packed_output C Qm (concretePlans hQm) A hA pieces sequence hpieces opF hfirst room htail
  let t := ((((3 + 2) + r) + 1) + 1)
  let earlier : Fin 0 → PrimitiveCall (a + t) := Fin.elim0
  let P := finitePackedCalls earlier Qm.call
  have hpack : ∀ j, planSource (P j).primitive.library :=
    terminalAppendedCallFamily_librarySources planSource earlier Qm.call
      (fun j => Fin.elim0 j) hQm
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  let value := fun x => additiveAComposedMiddle C Qm A pieces x
  have hcoordEval (x : Space a) (hx : x ∈ F.base) :
      v.eval (Fin.append x (F.branch x)) = value x := by
    rw [terminalStateCoordinate_eval]
    simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply,
      terminal_lastBlock_append] using hcoord x hx
  have hcomp : F.base ⊆ additiveACompositionDomain C Qm A pieces := by
    rw [hbase]
  have hdom (x : Space a) (hx : x ∈ F.base) :
      (x, value x) ∈ (pieces (!additiveAFirstEndpoint S)).domain C A
        (!additiveAFirstEndpoint S) := by
    have hxC := hcomp hx
    have hstate := (additiveAEndpointActionState_ordered C A hA hxC.1.1).2.2.1
    have hmid := (additiveA_full_composition C Qm A hA pieces sequence hpieces hxC).2.2.1
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hxC (!additiveAFirstEndpoint S)
    rw [hstate, ← hmid] at hd
    exact hd
  have hcut : F.base ⊆ additiveAMiddleCutDomain C A := fun x hx => (hcomp hx).1.1
  have data := additiveA_packed_last_arguments C A hA (!additiveAFirstEndpoint S)
      (.large centerL bL BL Qr DL opL) F P H hHreg hH
      (additiveALastOriginalEmbedding a r Qm.call.argumentCount) hambient hproj hcut v
      (fun _ _ => trivial) value hcoordEval (fun x hx => by rw [← hlast]; exact hdom x hx)
  have hinput (x : Space a) (hx : x ∈ F.base) :
      additiveAEndpointResidualStateArguments C A (!additiveAFirstEndpoint S) DL opL (x, value x) =
        additiveAEndpointOrdinaryResidualArguments C A (!additiveAFirstEndpoint S) DL opL x := by
    have hxC := hcomp hx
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
  have htailF : ∀ᶠ n in atTop, sequence n ∈ F.base := by simpa [hbase] using htail
  exact additiveA_large_last_reduction_with_sources planSource cohortSources C A hA (!additiveAFirstEndpoint S) Qr DL opL F P
    hpack hnew E hE hAdmit H hHreg hH (additiveALastOriginalEmbedding a r Qm.call.argumentCount) v
    value data hinput (fun x hx => additiveA_large_last_transfer C Qm A hA pieces sequence hpieces
      hlast (hcomp hx)) sequence htailF (fun x hx => (hcomp hx).1.1.1) roomL hregimes
    (additiveA_outer_linear C) houter words

theorem additiveA_finite_first_large_last_from_output :
    type_of% (@additiveA_finite_first_large_last_from_output_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)) :=
  @additiveA_finite_first_large_last_from_output_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)

theorem additiveA_finite_first_large_last_forward_from_output :
    type_of% (@additiveA_finite_first_large_last_from_output_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)) :=
  @additiveA_finite_first_large_last_from_output_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)

end Hilbert16.RawPackets
