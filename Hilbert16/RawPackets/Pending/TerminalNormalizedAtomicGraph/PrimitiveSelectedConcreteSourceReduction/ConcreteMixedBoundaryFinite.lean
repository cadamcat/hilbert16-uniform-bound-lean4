import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedIntegerSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Boundary-finite sources with a concrete integer plan

The shifted clock is finite. The integer source is the concrete factory,
and the plan stays with that source.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a}

theorem mixed_boundary_finite_source_forward (D : MixedBoundaryClockData C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop (𝓝 W)) :
    ∃ F : MixedBoundaryFiniteSource D limit,
      PrimitiveLibraryForwardPlanSources F.source.library := by
  obtain ⟨V⟩ := mixed_undamped_original_interior_center C D.undamped working (sequence ∘ D.subsequence)
    (fun n => admitted _) (large.comp D.strictMono.tendsto_atTop)
  obtain ⟨R⟩ := D.finite_field_room admitted limit converges W finite V.center V.center_room
  obtain ⟨N⟩ := mixed_charge_normalization_exists D.spec
  obtain ⟨Q, hQ⟩ := mixed_integer_source_with_forwardPlan R N
  obtain ⟨hW, hparams, _⟩ := D.finite_coefficients admitted limit converges W finite
  exact ⟨⟨W, hW, finite, V, R, N, Q, hparams⟩, hQ⟩

theorem mixed_boundary_finite_source_concrete (D : MixedBoundaryClockData C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop (𝓝 W)) :
    ∃ F : MixedBoundaryFiniteSource D limit,
      PrimitiveLibraryConcretePlanSources F.source.library := by
  obtain ⟨F, forward⟩ := mixed_boundary_finite_source_forward D admitted working limit converges large W finite
  exact ⟨F, forward.concretePlans⟩

end Hilbert16.RawPackets
