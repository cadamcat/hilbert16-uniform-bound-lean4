import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointReductions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFirstArgumentReductionGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundedWReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedEndpointReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedPrepared
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedWhole
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFastCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedWholeMiddle
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual finite mixed argument graphs at the original terminal caller -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def PrimitiveMixedDampedArgumentGraphControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (limit : Space a) (words : Finset (List (Fin a))) : Prop :=
  match P.model with
  | .mixed S C => S.damped = false ∨ ∃ V : MixedDampedPreparedSource C sequence limit,
      MixedDampedCutStateMargins C V ∧
      (∀ᶠ n in atTop, mixedDampedMiddleArguments (S := S) C V.cut (sequence n) ∈ V.source.room.kernel.domain) ∧
      V.WholeMiddle ∧ V.EndpointArgumentGraphs words
  | _ => True

/-- Original terminal inputs construct finite independent argument maps
and the actual first endpoint regular graph, linked to the SAME endpoint
reductions, middle source, cut and independent call room. Every previous
complete reduction and control is retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem primitive_selected_mixed_damped_argument_graph_alternative
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => P.model.clock i (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock i (sequence n)) atTop atTop))
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop))
    (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop (𝓝 ordinaryLimit))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      (PrimitiveRemainingBothLargeSourceRegime P sequence ∧
        PrimitiveMixedFastCenterControls P sequence ordinaryLimit ∧
        PrimitiveMixedIntegerSourceControls P sequence ordinaryLimit ∧
        PrimitiveMixedWholeMiddleControls P sequence ordinaryLimit ∧
        PrimitiveMixedEndpointControls P sequence ordinaryLimit ∧
        PrimitiveMixedFullCompositionControls P sequence ordinaryLimit ∧
        PrimitiveMixedBothLargeRatioControls P sequence ∧
        PrimitiveMixedDampedPreparedControls P sequence ordinaryLimit ∧
        PrimitiveMixedDampedStateControls P sequence ordinaryLimit ∧
        PrimitiveMixedDampedWholeControls P sequence ordinaryLimit ∧
        PrimitiveMixedDampedCallControls P sequence ordinaryLimit ∧
        PrimitiveMixedDampedEndpointControls P sequence ordinaryLimit ∧
        PrimitiveMixedDampedEndpointReductionControls P sequence ordinaryLimit words ∧
        PrimitiveMixedDampedArgumentGraphControls P sequence ordinaryLimit words) := by
  rcases primitive_selected_mixed_damped_endpoint_reduction_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | ⟨remaining,fast,source,middle,endpoint,full,ratioControls,prepared,stateControls,wholeControls,callControls,dampedEndpoints,dampedReductions⟩
  · exact Or.inl hdone
  · apply Or.inr
    refine ⟨remaining,fast,source,middle,endpoint,full,ratioControls,prepared,stateControls,wholeControls,callControls,dampedEndpoints,dampedReductions,?_⟩
    rcases P with ⟨K,model,library,stateRoom,working⟩
    cases model with
    | additiveA S C => trivial
    | additiveB S C => trivial
    | layer S C => trivial
    | stable S C => trivial
    | mixed S C =>
        rcases dampedReductions with hdamp | ⟨V,margins,ha,hwhole,rs⟩
        · exact Or.inl hdamp
        · exact Or.inr ⟨V,margins,ha,hwhole,mixed_damped_actual_endpoint_argument_graphs V words rs⟩

end Hilbert16.RawPackets
