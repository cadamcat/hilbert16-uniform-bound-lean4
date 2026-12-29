import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryLargeReduction
/-! # Divergent boundary reduction from endpoint data

The secondary calls and operations are built on the endpoint sources.
The open composition keeps those sources, and the boundary reduction
returns their concrete plans.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871.
-/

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

end Hilbert16.RawPackets
