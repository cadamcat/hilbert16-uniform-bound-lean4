import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalEndpointLimits
/-! # One actual damped mixed source before a fixed reciprocal-clock cut -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- The SAME source, actual ordinary center, fixed cut, strict profile
margins and clock limits. Input-state admission is a subsequent step. -/
structure MixedDampedPreparedSource (sequence : ℕ → Space a) (limit : Space a) where
  parameter_bound : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack
  source : MixedDampedMiddleSource (mixedRecenteredSpec S (C.layout limit).2.2.2.2.2
    C.parameterSlack C.parameterSlack_small parameter_bound)
  cut : ℝ
  cut_positive : 0 < cut
  amplitude_margin : C.amplitude*Real.exp (-S.fastLower*cut) < source.room.amp/2
  parameter_converges : Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop
    (𝓝 (C.layout limit).2.2.2.2.2)
  parameter_margin : ∀ᶠ n in atTop,
    ‖(C.layout (sequence n)).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖ < source.room.pSlack/2
  profiles : ∀ x ∈ K.domain,
    ‖mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
      (mixedReciprocalCut cut (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.1‖ < source.room.amp/2 ∧
    ‖mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
      (mixedReciprocalCut cut (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.2.1‖ < source.room.amp/2
  cut_converges : Tendsto (fun n => mixedReciprocalCut cut (C.layout (sequence n)).1
    (C.layout (sequence n)).2.1) atTop (𝓝 0)
  middle_length_large : Tendsto (fun n => mixedReciprocalMiddleLength cut (C.layout (sequence n)).1
    (C.layout (sequence n)).2.1) atTop atTop
  middle_damping_large : Tendsto (fun n => mixedReciprocalMiddleDamping cut (C.layout (sequence n)).1
    (C.layout (sequence n)).2.1) atTop atTop
  endpoint_regime : MixedReciprocalEndpointRegime cut
    (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)

end Hilbert16.RawPackets
