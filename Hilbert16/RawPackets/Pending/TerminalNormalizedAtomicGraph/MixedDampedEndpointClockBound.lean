import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalEndpointLimits
/-! # An actual bounded clock on each damped mixed endpoint -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Both endpoint sequences have the same two elapsed clock values.
The retained endpoint alternative supplies at least one actual bounded
clock, independently of the original clock-ratio regime.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_damped_endpoint_one_bounded_clock
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    {sequence : ℕ → Space a} {limit : Space a}
    (V : MixedDampedPreparedSource C sequence limit)
    (Q : MixedAuxiliaryRegimeSelection C sequence) (left : Bool) :
    ∃ i : Fin 2, BddAbove (Set.range fun n => (PrimitiveCertificate.mixed S C).clock i
      (mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n)))) := by
  have clocks (n : ℕ) := mixedDampedEndpointArguments_clocks C V.cut left _
    (((C.admitted _).mp (Q.admitted n)).1.ne') (((C.admitted _).mp (Q.admitted n)).2.1.ne')
  rcases V.endpoint_regime with ⟨l,w,hl,hw⟩ | ⟨hl,hw⟩ | ⟨hl,hw⟩
  · refine ⟨0,?_⟩
    exact ((hl.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (clocks n).1.symm)).bddAbove_range
  · refine ⟨1,?_⟩
    exact ((hw.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (clocks n).2.symm)).bddAbove_range
  · refine ⟨0,?_⟩
    exact ((hl.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (clocks n).1.symm)).bddAbove_range

end Hilbert16.RawPackets
