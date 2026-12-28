import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundedWReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedCompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedEndpointReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedFirstTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedLastTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedPrepared
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedWhole
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFastCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedEndpointSeries
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedPositive
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedSecondaryCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedSecondaryFlows
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedSecondaryOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedZeroCentralGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedZeroComplete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedZeroComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedZeroEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedZeroFirstGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedUndampedZeroFirstState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedWholeMiddle
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Rational boundary clock normalization at the original terminal caller -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def PrimitiveMixedBoundaryClockControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  match P.model with
  | .mixed _ C => Nonempty (MixedBoundaryClockData C sequence)
  | _ => True

/-- Original terminal inputs construct an invertible rational signed
clock normalization of the remaining positive zero-rate boundary. The
normalized rates have zero limiting slope and the same analytic field;
one selected second clock is finite or divergent.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem primitive_selected_mixed_boundary_clock_alternative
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
    (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      (((((((((((((((((((PrimitiveRemainingBothLargeSourceRegime P sequence ∧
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
        PrimitiveMixedDampedArgumentGraphControls P sequence ordinaryLimit words ∧
        PrimitiveMixedDampedFirstTransferControls P sequence ordinaryLimit words hzero ∧
        PrimitiveMixedDampedMiddleTransferControls P sequence ordinaryLimit words hzero ∧
        PrimitiveMixedDampedLastTransferControls P sequence ordinaryLimit words hzero) ∧
        PrimitiveRemainingUndampedMixedModel P) ∧ PrimitiveMixedUndampedCenterControls P sequence) ∧ PrimitiveMixedUndampedSourceControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedCallControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedEndpointControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedCompositionControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedResidualSlopeControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedZeroEndpointControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedSecondaryCallControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedSecondaryFlowControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedSecondaryOperationControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedEndpointSeriesControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedZeroFullCompositionControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedZeroFirstSourceGraphControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedZeroFirstEndpointStateControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedZeroCentralGraphControls P sequence ordinaryLimit) ∧
        PrimitiveMixedUndampedPositiveBoundaryControls P sequence ordinaryLimit) ∧
        PrimitiveMixedBoundaryClockControls P sequence) := by
  rcases primitive_selected_mixed_undamped_zero_complete_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words hzero with hdone | hr
  · exact Or.inl hdone
  · rcases P with ⟨K,model,library,stateRoom,working⟩
    cases model with
    | additiveA S C => exact Or.inr ⟨hr,trivial⟩
    | additiveB S C => exact Or.inr ⟨hr,trivial⟩
    | layer S C => exact Or.inr ⟨hr,trivial⟩
    | stable S C => exact Or.inr ⟨hr,trivial⟩
    | mixed S C =>
        exact Or.inr ⟨hr,mixed_boundary_clock_data_exists admitted hr.2⟩

end Hilbert16.RawPackets
