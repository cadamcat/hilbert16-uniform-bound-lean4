import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeActualSecondaryCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedZeroSlope
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedZeroSlopeReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Zero-slope reduction from a prepared source

The secondary calls, operations and open composition are built on the
endpoint data. The boundary reduction keeps the concrete plans.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}

private theorem zero_slope_boundary_from_prepared_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (endpointSource : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J}
      {L : RetestablePrimitiveLibrary model}, PrimitiveLibraryForwardPlanSources L → source L)
    (U : MixedUndampedPreparedSource C V limit 0 rates)
    (hQ : source U.source.library)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (hdamp : S.damped = false) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, source (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  have whole := mixed_undamped_actual_whole_middle U hdamp
  have middle := mixed_undamped_actual_middle_call_room U admitted
  obtain ⟨D, hsrc⟩ := mixed_zero_slope_endpoint_sources_forward U admitted working middle
  obtain ⟨T⟩ := mixed_zero_slope_secondary_call_rooms D
  obtain ⟨O⟩ := mixed_zero_slope_secondary_operations T
  exact zero_slope_boundary_reduction_with_librarySources O source hQ (fun left => endpointSource (hsrc left))
    (O.full_composition (mixed_zero_slope_endpoint_series O hdamp) whole) words

theorem zero_slope_boundary_from_prepared_forward
    (U : MixedUndampedPreparedSource C V limit 0 rates)
    (hQ : PrimitiveLibraryForwardPlanSources U.source.library)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (hdamp : S.damped = false) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) :=
  zero_slope_boundary_from_prepared_with_librarySources
    (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h) U hQ admitted working hdamp words

theorem zero_slope_boundary_from_prepared
    (U : MixedUndampedPreparedSource C V limit 0 rates)
    (hQ : PrimitiveLibraryConcretePlanSources U.source.library)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (hdamp : S.damped = false) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) :=
  zero_slope_boundary_from_prepared_with_librarySources
    (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.concretePlans)
    U hQ admitted working hdamp words

end Hilbert16.RawPackets
