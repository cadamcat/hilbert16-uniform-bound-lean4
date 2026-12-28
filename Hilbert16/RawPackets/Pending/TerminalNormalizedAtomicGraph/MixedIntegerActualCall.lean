import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastCenteredField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Actual mixed inputs construct a fixed source-backed normalized call -/

set_option autoImplicit false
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

/-- Original fast-center data choose the source BEFORE the fixed cut.
The actual gauge input, independent amplitudes and ordinary parameters
then enter that SAME source, with an independent admitted chamber.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_bounded_W_actual_source_call {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) (W : ℝ)
    (hξ : Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)))
    (data : MixedFastCenteredFieldData C N sequence limit W) :
    Nonempty (MixedIntegerActualCall C N sequence
      (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) := by
  obtain ⟨r,z,v,M,hr,hrS,hworking,hz,hd,hs,hv,hvs,hM,htail,hstate,hgauge,⟨R⟩⟩ := data
  obtain ⟨Q⟩ := mixed_integer_source_exists R N
  obtain ⟨A,hA,hmargin,hinput,hprofiles,hq,hparam,hi,hadmit⟩ :=
    mixed_integer_source_fixed_cut C N sequence admitted large z v hv hgauge hξ R Q
  exact ⟨{ center := v+S.stateCenter
           center_room := hstate
           fieldRoom := R
           source := Q
           cut := A
           cut_positive := hA
           profile_margin := hmargin
           profiles := hprofiles
           residual_large := hq
           ordinary_converges := hparam
           inputLimit := z A-v
           input_margin := hinput
           input_converges := hi
           admitted := hadmit
           independent_room := mixed_integer_actual_call_room C R N Q sequence admitted limit converges
             large A hA.le (hmargin.trans (half_lt_self Q.room.amp_pos)) hparam (z A-v)
             (hinput.trans (half_lt_self Q.room.inRad_pos)) hi }⟩

end Hilbert16.RawPackets
