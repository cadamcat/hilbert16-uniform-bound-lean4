import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.ZeroBase
/-! # Zero-base one-rate specifications for bounded second mixed clocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

/-- A bounded mixed gauge field yields an actual one-rate specification.
Its integer charges have one common scale; its ordinary parameters retain
an independent middle shift and every old bounded coefficient copy.
Source: 07-regular.tex:24–40; 10-terminal.tex:846–945,973–1029,1085–1105. -/
def MixedBoundedWFieldRoom.integerSpec {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) : LayerSpec where
  left := N.left
  right := N.right
  ordinaryDimension := mixedIntegerOrdinaryCount S
  base := Hilbert16.TerminalAnnuli.zeroBase (mixedIntegerOrdinaryCount S) 0 (R.integerRadius/4)
    (R.integerRadius/4) (by linarith [R.integerRadius_positive]) (by linarith [R.integerRadius_positive])
    (mixedIntegerParameter 0 ξ) (R.integerRadius/4) (by linarith [R.integerRadius_positive])
  field := R.integerField N
  profileRadius := R.integerRadius/4
  profileRadius_positive := by linarith [R.integerRadius_positive]
  zero_layers := R.integerField_zero N
  larger_room := by
    intro t y E H α ht hE hH hy hα
    change ∃ s ∈ Icc (0 : ℝ) 1, ‖t-(s : ℂ)‖ < R.integerRadius/4 at ht
    change ‖y-(0 : ℂ)‖ < R.integerRadius/4+2*(R.integerRadius/4) at hy
    change ‖α-complexify (mixedIntegerParameter 0 ξ)‖ < R.integerRadius/4 at hα
    apply R.integerField_room N
    · obtain ⟨s, hs, hts⟩ := ht
      exact ⟨s, hs, hts.trans (by linarith [R.integerRadius_positive])⟩
    · have hstate : ‖y‖ < R.integerRadius/4+2*(R.integerRadius/4) := by simpa using hy
      linarith [R.integerRadius_positive]
    · exact hE.trans (by linarith [R.integerRadius_positive])
    · exact hH.trans (by linarith [R.integerRadius_positive])
    · exact hα.trans (by linarith [R.integerRadius_positive])

theorem MixedBoundedWFieldRoom.integerSpec_base_zero {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (x : Space (1+1+(R.integerSpec N).ordinaryDimension)) :
    (R.integerSpec N).base.field.realValue x = 0 :=
  Hilbert16.TerminalAnnuli.zeroBase_field _ _ _ _ _ _ _ _ _ x

end Hilbert16.RawPackets
