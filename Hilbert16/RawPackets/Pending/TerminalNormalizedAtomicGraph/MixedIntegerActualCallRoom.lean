import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfileLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Actual integer mixed middle calls retain an independent chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Actual fixed-cut profile limits and the actual gauge input enter a
full independent ordinary ball and clock half-space for the SAME source.
No further subsequence is needed for the original convergent coefficients.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_integer_actual_call_room {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (A : ℝ) (hA : 0 ≤ A) (hmargin : C.amplitude*Real.exp (-A) < Q.room.amp)
    (hparam : Tendsto (fun n => mixedIntegerParameter (A/N.clock (C.layout (sequence n)).1)
      (mixedBoundedWParameters C (sequence n))) atTop (𝓝 (R.integerSpec N).base.parameterCenter))
    (w : ℝ) (hw : |w| < Q.room.inRad)
    (hi : Tendsto (fun n => mixedIntegerGaugeTrajectory C v (sequence n)
      (A/N.clock (C.layout (sequence n)).1)) atTop (𝓝 w)) :
    Nonempty (LargeTerminalCallRoom Q.call (fun n => mixedIntegerArguments C R N A (sequence n))) := by
  obtain ⟨he,hh⟩ := mixed_integer_profiles_limits C N sequence limit converges A
  have hb (n : ℕ) := mixed_integer_profiles_bound C N A hA (sequence n) (admitted n)
  have helt := (le_of_tendsto he.norm (Eventually.of_forall fun n => (hb n).1)).trans_lt hmargin
  have hhlt := (le_of_tendsto hh.norm (Eventually.of_forall fun n => (hb n).2)).trans_lt hmargin
  have hlayout (x : Space a) : (Q.room.certificate Q.positive).layout (mixedIntegerArguments C R N A x) =
      (N.clock (C.layout x).1-2*A,
        layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
        layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),
        mixedIntegerGaugeTrajectory C v x (A/N.clock (C.layout x).1),
        mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x)) :=
    (layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).apply_symm_apply _
  have hclock : Tendsto (fun n => ((Q.room.certificate Q.positive).layout
      (mixedIntegerArguments C R N A (sequence n))).1) atTop atTop := by
    simp_rw [hlayout]
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(2*A)) (N.clock_large _ large)
  apply mixed_integer_independent_room Q (fun n => mixedIntegerArguments C R N A (sequence n))
    (layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout limit).2.2.1))
    (layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout limit).2.2.2.1)) w
    hclock ?_ ?_ ?_ ?_ helt hhlt ?_
  · simpa only [hlayout] using! he
  · simpa only [hlayout] using! hh
  · simpa only [hlayout] using! hi
  · simpa only [hlayout] using! hparam
  · change |w-0| < Q.room.inRad
    simpa only [sub_zero] using hw

end Hilbert16.RawPackets
