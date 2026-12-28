import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # A fixed cut admits actual mixed gauges to one previously chosen source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The source is fixed before the cut. Both profile vectors and the
actual gauge input have a strict half-radius margin, and every actual
middle argument eventually belongs to that SAME independent kernel room.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_integer_source_fixed_cut {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (z : ℝ → ℝ) (v : ℝ) (hv : Tendsto z atTop (𝓝 v))
    (hfixed : ∀ A : ℝ, 0 ≤ A → Tendsto
      (fun n => mixedIntegerGaugeTrajectory C (v+S.stateCenter) (sequence n)
        (A/N.clock (C.layout (sequence n)).1)) atTop (𝓝 (z A-v)))
    {ξ : Space (mixedBoundedWParameterCount S)}
    (hξ : Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop (𝓝 ξ))
    (R : MixedBoundedWFieldRoom S (v+S.stateCenter) ξ) (Q : MixedIntegerSource R N) :
    ∃ A : ℝ, 0 < A ∧ C.amplitude*Real.exp (-A) < Q.room.amp/2 ∧
      |z A-v| < Q.room.inRad/2 ∧
      (∀ x ∈ K.domain,
        ‖layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1)‖ < Q.room.amp/2 ∧
        ‖layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1)‖ < Q.room.amp/2) ∧
      Tendsto (fun n => N.clock (C.layout (sequence n)).1-2*A) atTop atTop ∧
      Tendsto (fun n => mixedIntegerParameter (A/N.clock (C.layout (sequence n)).1)
        (mixedBoundedWParameters C (sequence n))) atTop (𝓝 (R.integerSpec N).base.parameterCenter) ∧
      Tendsto (fun n => mixedIntegerGaugeTrajectory C (v+S.stateCenter) (sequence n)
        (A/N.clock (C.layout (sequence n)).1)) atTop (𝓝 (z A-v)) ∧
      ∀ᶠ n in atTop, mixedIntegerArguments C R N A (sequence n) ∈ Q.room.kernel.domain := by
  have hz : Tendsto (fun A => |z A-v|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,abs_zero] using (hv.sub_const v).abs
  have hc : Tendsto (fun A : ℝ => C.amplitude*Real.exp (-A)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C.amplitude)).mul
      Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨A,hA,hnear,hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hz.eventually (Iio_mem_nhds (half_pos Q.room.inRad_pos))).and
      (hc.eventually (Iio_mem_nhds (half_pos Q.room.amp_pos))))).exists
  have hp (x : Space a) (hx : x ∈ K.domain) :
      ‖layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1)‖ < Q.room.amp/2 ∧
      ‖layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1)‖ < Q.room.amp/2 := by
    have h := mixed_integer_profiles_bound C N A hA.le x hx
    exact ⟨h.1.trans_lt hsmall,h.2.trans_lt hsmall⟩
  obtain ⟨hq,hparam⟩ := N.original_middle_limits C sequence large ξ hξ A
  have hi := hfixed A hA.le
  have hnearFull := hnear.trans (half_lt_self Q.room.inRad_pos)
  refine ⟨A,hA,hsmall,hnear,hp,hq,hparam,hi,?_⟩
  have hip : ∀ᶠ n in atTop,
      |mixedIntegerGaugeTrajectory C (v+S.stateCenter) (sequence n)
        (A/N.clock (C.layout (sequence n)).1)| < Q.room.inRad :=
    hi.abs.eventually (Iio_mem_nhds hnearFull)
  have hparameter : Tendsto (fun n => ‖mixedIntegerParameter (A/N.clock (C.layout (sequence n)).1)
      (mixedBoundedWParameters C (sequence n))-mixedIntegerParameter 0 ξ‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,norm_zero] using
      (hparam.sub_const (mixedIntegerParameter 0 ξ)).norm
  filter_upwards [hq.eventually (eventually_gt_atTop Q.room.thr),hip,
    hparameter.eventually (Iio_mem_nhds Q.room.pSlack_pos)] with n hn hi hparam
  apply ((Q.room.certificate Q.positive).admitted _).mpr
  change Q.room.thr < ((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S))
      (mixedIntegerArguments C R N A (sequence n))).1 ∧
    ‖((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S))
      (mixedIntegerArguments C R N A (sequence n))).2.1‖ < Q.room.amp ∧
    ‖((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S))
      (mixedIntegerArguments C R N A (sequence n))).2.2.1‖ < Q.room.amp ∧
    |((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S))
      (mixedIntegerArguments C R N A (sequence n))).2.2.2.1-0| < Q.room.inRad ∧
    ‖((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S))
      (mixedIntegerArguments C R N A (sequence n))).2.2.2.2-
        mixedIntegerParameter 0 ξ‖ < Q.room.pSlack
  simp only [mixedIntegerArguments,ContinuousLinearEquiv.apply_symm_apply,sub_zero]
  exact ⟨hn,((hp _ (admitted n)).1.trans (half_lt_self Q.room.amp_pos)),
    ((hp _ (admitted n)).2.trans (half_lt_self Q.room.amp_pos)),hi,hparam⟩

end Hilbert16.RawPackets
