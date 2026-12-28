import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeBoundaryAlternative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryFinite
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryFiniteReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Finite boundary clock from a positive zero-rate slope

The rational clock normalization is fixed first. A finite shifted clock
uses the concrete boundary-finite reduction. A divergent shifted clock
is retained.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

theorem mixed_boundary_finite_from_positive_forward (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (boundary : MixedUndampedPositiveBoundaryData C sequence)
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
    ∃ D : MixedBoundaryClockData C sequence,
      Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop atTop := by
  obtain ⟨D⟩ := mixed_boundary_clock_data_exists admitted boundary
  rcases D.second_limit with ⟨W, _, finite⟩ | hlarge
  · obtain ⟨F, hQ⟩ := mixed_boundary_finite_source_forward D admitted working limit converges
      large W finite
    exact Or.inl (mixed_boundary_finite_reduction_with_librarySources F
      (fun L => PrimitiveLibraryForwardPlanSources L) hQ admitted working converges large words)
  · exact Or.inr ⟨D, hlarge⟩

theorem mixed_boundary_finite_from_positive (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (boundary : MixedUndampedPositiveBoundaryData C sequence)
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
    ∃ D : MixedBoundaryClockData C sequence,
      Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop atTop := by
  rcases mixed_boundary_finite_from_positive_forward C sequence admitted working limit converges
      large boundary words with ⟨R, forward, regimes⟩ | large
  · exact Or.inl ⟨R, fun j => (forward j).concretePlans, regimes⟩
  · exact Or.inr large

#print axioms mixed_boundary_finite_from_positive_forward

end Hilbert16.RawPackets
