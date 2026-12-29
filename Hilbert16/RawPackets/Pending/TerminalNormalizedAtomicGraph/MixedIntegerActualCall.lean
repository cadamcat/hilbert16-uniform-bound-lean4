import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastCenteredField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerAdmission
/-! # Actual mixed inputs construct a fixed source-backed normalized call -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

structure MixedIntegerActualCall {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (sequence : ℕ → Space a)
    (ξ : Space (mixedBoundedWParameterCount S)) where
  center : ℝ
  center_room : |center-S.stateCenter| < S.stateRadius
  fieldRoom : MixedBoundedWFieldRoom S center ξ
  source : MixedIntegerSource fieldRoom N
  cut : ℝ
  cut_positive : 0 < cut
  profile_margin : C.amplitude*Real.exp (-cut) < source.room.amp/2
  profiles : ∀ x ∈ K.domain,
    ‖layerProfiles N.left cut 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1)‖ < source.room.amp/2 ∧
    ‖layerProfiles N.right cut 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1)‖ < source.room.amp/2
  residual_large : Tendsto (fun n => N.clock (C.layout (sequence n)).1-2*cut) atTop atTop
  ordinary_converges : Tendsto (fun n => mixedIntegerParameter (cut/N.clock (C.layout (sequence n)).1)
    (mixedBoundedWParameters C (sequence n))) atTop (𝓝 (mixedIntegerParameter 0 ξ))
  inputLimit : ℝ
  input_margin : |inputLimit| < source.room.inRad/2
  input_converges : Tendsto (fun n => mixedIntegerGaugeTrajectory C center (sequence n)
    (cut/N.clock (C.layout (sequence n)).1)) atTop (𝓝 inputLimit)
  admitted : ∀ᶠ n in atTop, mixedIntegerArguments C fieldRoom N cut (sequence n) ∈ source.room.kernel.domain
  independent_room : Nonempty (LargeTerminalCallRoom source.call
    (fun n => mixedIntegerArguments C fieldRoom N cut (sequence n)))

end Hilbert16.RawPackets
