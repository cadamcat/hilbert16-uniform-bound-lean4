import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeWholeFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryLargeReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Divergent boundary reduction from endpoint data

The secondary calls and operations are built on the endpoint sources.
The open composition keeps those sources, and the boundary reduction
returns their concrete plans.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

theorem boundary_large_reduction_from_endpoint_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source F.source.library)
    (T : MixedBoundaryLargeEndpointData F)
    (hsrc : ∀ left, source (T.source left).library)
    (admitted : ∀ n, sequence n ∈ K.domain) (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, source (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  have whole := F.whole_middle admitted
  obtain ⟨B⟩ := mixed_boundary_large_secondary_call_rooms T
  obtain ⟨O⟩ := mixed_boundary_large_secondary_operations B
  exact boundary_large_boundary_reduction_with_librarySources O source hQ hsrc
    (O.full_composition (mixed_boundary_large_endpoint_series O) whole) words

theorem boundary_large_reduction_from_endpoint
    (hQ : PrimitiveLibraryConcretePlanSources F.source.library)
    (T : MixedBoundaryLargeEndpointData F)
    (hsrc : ∀ left, PrimitiveLibraryConcretePlanSources (T.source left).library)
    (admitted : ∀ n, sequence n ∈ K.domain) (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) :=
  boundary_large_reduction_from_endpoint_with_librarySources F (fun L => PrimitiveLibraryConcretePlanSources L)
    hQ T hsrc admitted words

end Hilbert16.RawPackets
