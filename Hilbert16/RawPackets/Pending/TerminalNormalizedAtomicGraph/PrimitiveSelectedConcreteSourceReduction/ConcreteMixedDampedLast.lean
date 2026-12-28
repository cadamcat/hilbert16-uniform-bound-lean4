import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedLastTransferGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleTransferGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedFirst
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Damped middle and last transfers from the concrete first transfer

The first transfer already keeps the endpoint plans. The middle call is
appended, the last endpoint is pulled back, and the boundary reduction
reads the resulting interior base and regimes.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {S : MixedSpec} {sequence : ℕ → Space a} {limit : Space a}

private theorem mixed_damped_boundary_from_endpoints_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (endpointSource : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J}
      {L : RetestablePrimitiveLibrary model}, PrimitiveLibraryForwardPlanSources L → source L)
    (P : AdmittedPrimitive a) (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : source V.source.library)
    (endpoints : V.EndpointPullbacks) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ B : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, source (B.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B))) ∧
      (PrimitiveLibraryForwardPlanSources V.source.library →
        ∃ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) := by
  obtain ⟨Q, σ, hσ, R, aligned, hEnds, regimes, room, _, firstReg, tail⟩ :=
    mixed_damped_first_transfer_from_forward_endpoints P C model working V endpoints words hzero
  let point := fun n => sequence (Q.subsequence (σ n))
  have hfirst (n : ℕ) : point n ∈ (mixedFirstTransferGraph C V.cut (R true).rewriting hzero).base :=
    (tail n).2.2.2.2.1
  have hcut (n : ℕ) := (tail n).2.1
  have hmiddleBase (n : ℕ) : point n ∈
      (mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero).base :=
    mixedMiddleCallGraph_base_of_actual C V Q.swapped (R true).rewriting hzero
      (hfirst n) (hcut n) (tail n).2.2.1
  have middleCallRegimes := mixedMiddleCallCalls_regimes C V Q.swapped (R true).rewriting hzero point
    hfirst hcut firstReg room
  have middleRegimes := mixedMiddleTransferCalls_regimes C V Q.swapped (R true).rewriting hzero point
    middleCallRegimes
  have middleTail : ∀ n, point n ∈ P.kernel.domain ∧
      mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (point n) ∈ V.source.room.kernel.domain ∧
      V.EndpointIdentity (point n) ∧
      (let F := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
       point n ∈ F.base ∧ Fin.append (point n) (F.branch (point n)) ∈ F.ambient ∧
         F.equation (Fin.append (point n) (F.branch (point n))) = 0 ∧
         lastBlockCLM ((2 + a) + (R true).rewriting.extra) 1 (F.branch (point n)) 0 =
           P.kernel.solution (point n)
             (mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1) ∧
         terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
           (terminalExtensionOldProjection a ((2 + a) + (R true).rewriting.extra) 1
             (Fin.append (point n) (F.branch (point n)))) = kernelBoundaryGraphSequence (R true) n) ∧
      (let M := mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero
       point n ∈ M.base ∧ Fin.append (point n) (M.branch (point n)) ∈ M.ambient ∧
         M.equation (Fin.append (point n) (M.branch (point n))) = 0 ∧
         lastBlockCLM ((((2 + a) + (R true).rewriting.extra) + 1) + ((a + 1) + MixedOriginalArity S)) 1
           (M.branch (point n)) 0 =
           P.kernel.solution (point n)
             (1 - mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1) ∧
         terminalExtensionNewProjection a (((2 + a) + (R true).rewriting.extra) + 1)
           ((a + 1) + MixedOriginalArity S)
           (terminalExtensionOldProjection a
             ((((2 + a) + (R true).rewriting.extra) + 1) + ((a + 1) + MixedOriginalArity S)) 1
             (Fin.append (point n) (M.branch (point n)))) =
           mixedDampedMiddleAnchor C V.cut Q.swapped (point n)) := by
    intro n
    obtain ⟨hx, hc, hmiddle, hidentity, hfirstFacts⟩ := tail n
    let M := mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero
    refine ⟨hx, hc, hmiddle, hidentity, hfirstFacts, hmiddleBase n, (M.tied _ (hmiddleBase n)).1,
      (M.tied _ (hmiddleBase n)).2, ?_, ?_⟩
    · exact mixedMiddleTransferGraph_cut_state C V Q.swapped (R true).rewriting hzero (hmiddleBase n) hc
    · exact mixedMiddleTransferGraph_anchor C V Q.swapped (R true).rewriting hzero (hfirst n) hc
  have hmiddle (n : ℕ) : point n ∈
      (mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero).base :=
    (middleTail n).2.2.2.2.2.1
  have hpull (n : ℕ) : point n ∈
      (mixedLastPullbackGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).base := by
    apply (mixedLastPullbackGraph_base C V Q.swapped (R true).rewriting (R false).rewriting hzero _
      (hcut n)).mpr
    refine ⟨hmiddle n, ?_⟩
    simpa only [aligned false] using (R false).admissible n
  have hinterior (n : ℕ) : point n ∈
      (mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).base :=
    mixedInteriorTransferGraph_base_of_actual C V Q.swapped (R true).rewriting (R false).rewriting hzero
      (hpull n) (hcut n)
  have heq : (fun n => Fin.append (mixedDampedEndpointArguments C V.cut false (point n))
      ((R false).rewriting.graph.branch (mixedDampedEndpointArguments C V.cut false (point n)))) =
        kernelBoundaryGraphSequence (R false) := by
    funext n
    unfold kernelBoundaryGraphSequence
    rw [aligned false]
  have inner (j : Fin (R false).rewriting.callCount) : Nonempty (TerminalCallSequenceRegime
      ((R false).rewriting.call j)
      (fun n => Fin.append (mixedDampedEndpointArguments C V.cut false (point n))
        ((R false).rewriting.graph.branch (mixedDampedEndpointArguments C V.cut false (point n))))) := by
    rw [heq]
    exact regimes false j
  have argRegimes := mixedLastArgumentCalls_regimes C V Q.swapped (R true).rewriting hzero point
    middleRegimes
  have pullRegimes := mixedLastPullbackCalls_regimes C V Q.swapped (R true).rewriting (R false).rewriting
    hzero point hmiddle hcut argRegimes inner
  have lastReg := mixedLastTransferCalls_regimes C V Q.swapped (R true).rewriting (R false).rewriting
    hzero point pullRegimes
  have lastTail : ∀ n, point n ∈ P.kernel.domain ∧
      mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (point n) ∈ V.source.room.kernel.domain ∧
      V.EndpointIdentity (point n) ∧
      (let F := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
       point n ∈ F.base ∧ Fin.append (point n) (F.branch (point n)) ∈ F.ambient ∧
         F.equation (Fin.append (point n) (F.branch (point n))) = 0 ∧
         lastBlockCLM ((2 + a) + (R true).rewriting.extra) 1 (F.branch (point n)) 0 =
           P.kernel.solution (point n)
             (mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1) ∧
         terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
           (terminalExtensionOldProjection a ((2 + a) + (R true).rewriting.extra) 1
             (Fin.append (point n) (F.branch (point n)))) = kernelBoundaryGraphSequence (R true) n) ∧
      (let M := mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero
       point n ∈ M.base ∧ Fin.append (point n) (M.branch (point n)) ∈ M.ambient ∧
         M.equation (Fin.append (point n) (M.branch (point n))) = 0 ∧
         lastBlockCLM ((((2 + a) + (R true).rewriting.extra) + 1) + ((a + 1) + MixedOriginalArity S)) 1
           (M.branch (point n)) 0 =
           P.kernel.solution (point n)
             (1 - mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1) ∧
         terminalExtensionNewProjection a (((2 + a) + (R true).rewriting.extra) + 1)
           ((a + 1) + MixedOriginalArity S)
           (terminalExtensionOldProjection a
             ((((2 + a) + (R true).rewriting.extra) + 1) + ((a + 1) + MixedOriginalArity S)) 1
             (Fin.append (point n) (M.branch (point n)))) =
           mixedDampedMiddleAnchor C V.cut Q.swapped (point n)) ∧
      (let T := mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero
       point n ∈ T.base ∧ Fin.append (point n) (T.branch (point n)) ∈ T.ambient ∧
         T.equation (Fin.append (point n) (T.branch (point n))) = 0 ∧
         (mixedInteriorTransferValue C V (R true).rewriting (R false).rewriting).eval
           (Fin.append (point n) (T.branch (point n))) = P.kernel.transfer (point n) ∧
         terminalImplicitGraphProjection
           (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) (R true).rewriting.extra))
           (terminalExtensionOldProjection a
             (MixedLastArgumentExtra a S (R true).rewriting.extra + (R false).rewriting.extra) 1
             (Fin.append (point n) (T.branch (point n)))) = kernelBoundaryGraphSequence (R false) n) := by
    intro n
    obtain ⟨hx, hc, ha, hi, hfirstFacts, hmiddleFacts⟩ := middleTail n
    let T := mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero
    refine ⟨hx, hc, ha, hi, hfirstFacts, hmiddleFacts, hinterior n, (T.tied _ (hinterior n)).1,
      (T.tied _ (hinterior n)).2, ?_, ?_⟩
    · exact mixedInteriorTransferValue_eval C V Q.swapped (R true).rewriting (R false).rewriting hzero
        (hinterior n)
    · exact (mixedLastTransferGraph_inner C V Q.swapped (R true).rewriting (R false).rewriting hzero
        (hmiddle n) hc).trans (congrFun heq n)
  exact mixed_damped_boundary_reduction_with_librarySources source V hQ words hzero Q σ hσ R
    (fun left j => endpointSource (hEnds left j))
    (fun n => (lastTail n).2.2.2.2.2.2.1) lastReg

theorem mixed_damped_boundary_from_endpoints_forwardPlan
    (P : AdmittedPrimitive a) (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : PrimitiveLibraryForwardPlanSources V.source.library)
    (endpoints : V.EndpointPullbacks) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ B : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B))) ∧
      (PrimitiveLibraryForwardPlanSources V.source.library →
        ∃ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) :=
  mixed_damped_boundary_from_endpoints_with_librarySources
    (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h) P C model working V hQ endpoints
    words hzero

theorem mixed_damped_boundary_from_endpoints_with_middle
    (P : AdmittedPrimitive a) (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (endpoints : V.EndpointPullbacks) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ B : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B))) ∧
      (PrimitiveLibraryForwardPlanSources V.source.library →
        ∃ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) :=
  mixed_damped_boundary_from_endpoints_with_librarySources
    (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.concretePlans)
    P C model working V hQ endpoints words hzero

theorem mixed_damped_boundary_from_endpoints
    (P : AdmittedPrimitive a) (C : MixedCertificate P.kernel S)
    (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (endpoints : V.EndpointPullbacks) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ B : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  obtain ⟨B, concrete, regimes, _⟩ :=
    mixed_damped_boundary_from_endpoints_with_middle P C model working V hQ endpoints words hzero
  exact ⟨B, concrete, regimes⟩

end Hilbert16.RawPackets
