import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedUndampedPrepared
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedUndampedReduction
/-! # Undamped positive reduction from an interior center

The prepared source keeps its concrete plan. The whole middle and the
ordinary endpoint composition do not change that source.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

theorem mixed_undamped_positive_from_interior_forwardPlan {sequence : ℕ → Space a}
    (V : MixedUndampedInteriorCenter C sequence) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (r : ℝ) (hr : 0 < r) (rates : MixedUndampedSlopeData S r)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r))
    (hdamp : S.damped = false) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  obtain ⟨U, hQ⟩ := mixed_undamped_prepare_source_forwardPlan C V admitted limit converges largeL largeW
    r rates ratio
  have whole := mixed_undamped_actual_whole_middle U hdamp
  have middle := mixed_undamped_actual_middle_call_room U admitted
  have endpoints := mixed_undamped_actual_positive_endpoints U hr working middle
  have composition := mixed_undamped_actual_ordinary_composition U whole endpoints
  exact mixed_undamped_positive_reduction_forwardPlan C U hQ whole composition words

end Hilbert16.RawPackets
