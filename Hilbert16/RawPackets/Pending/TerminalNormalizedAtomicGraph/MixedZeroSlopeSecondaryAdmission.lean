import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryStates
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Actual admission to both endpoint sources after a single fixed cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- One fixed cut, chosen after both sources, gives actual admission and
half-margins for both entire secondary middle paths. Only the original
interior state estimate and the retained working profile bounds are used.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_zero_slope_secondary_cut_exists (D : MixedZeroSlopeEndpointData U) :
    Nonempty (MixedZeroSlopeSecondaryCutData D) := by
  let ε := min ((D.source true).room.inRad/2) ((D.source false).room.inRad/2)
  have hε : 0 < ε := lt_min (half_pos (D.source true).room.inRad_pos)
    (half_pos (D.source false).room.inRad_pos)
  obtain ⟨A₀,hA₀,hstates⟩ := mixed_zero_slope_secondary_states D ε hε
  let η := min ((D.source true).room.amp/2) ((D.source false).room.amp/2)
  have hη : 0 < η := lt_min (half_pos (D.source true).room.amp_pos)
    (half_pos (D.source false).room.amp_pos)
  have hdecay : Tendsto (fun A : ℝ => C.amplitude*Real.exp (-A)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C.amplitude)).mul
      Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨A,hA₀A,hsmall⟩ := ((eventually_ge_atTop A₀).and
    (hdecay.eventually (gt_mem_nhds hη))).exists
  have hA : 0 < A := hA₀.trans_le hA₀A
  have hεleft (left : Bool) : ε ≤ (D.source left).room.inRad/2 := by
    cases left
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hmargin (left : Bool) : C.amplitude*Real.exp (-A) < (D.source left).room.amp/2 := by
    cases left
    · exact hsmall.trans_le (min_le_right _ _)
    · exact hsmall.trans_le (min_le_left _ _)
  have hp (n : ℕ) (left : Bool) :
      ‖layerProfiles D.normalization.left A 1
        (mixedPositiveAmplitudes S.left (C.layout (D.endpointPoint n left)).2.2.1)‖ < (D.source left).room.amp/2 ∧
      ‖layerProfiles D.normalization.right A 1
        (mixedPositiveAmplitudes S.right (C.layout (D.endpointPoint n left)).2.2.2.1)‖ < (D.source left).room.amp/2 := by
    have hb := D.endpoint_box n left
    have he : ‖(C.layout (D.endpointPoint n left)).2.2.1‖ ≤ C.amplitude := by
      simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.1
    have hd : ‖(C.layout (D.endpointPoint n left)).2.2.2.1‖ ≤ C.amplitude := by
      simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.2.1
    exact ⟨((layerProfiles_norm_le_exponential _ _ _ hA.le).trans
      (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm _ _).trans he) (Real.exp_nonneg _))).trans_lt (hmargin left),
      ((layerProfiles_norm_le_exponential _ _ _ hA.le).trans
      (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm _ _).trans hd) (Real.exp_nonneg _))).trans_lt (hmargin left)⟩
  have hlimits (left : Bool) := D.normalization.original_middle_limits C
    (fun n => D.endpointPoint n left) (D.large left) _ (D.parameters left) A
  have hs : ∀ᶠ n in atTop, ∀ left, 2*A < D.endpointClock n left ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |D.secondaryState A n left s| < (D.source left).room.inRad/2 := by
    filter_upwards [hstates A hA₀A] with n hn
    intro left
    exact ⟨(hn left).1,fun s ht => ((hn left).2 s ht).trans_le (hεleft left)⟩
  refine ⟨{ cut := A,positive := hA,amplitude_margin := hmargin,profiles := hp
            residual_large := fun left => (hlimits left).1
            parameters := fun left => (hlimits left).2,states := hs,admitted := ?_ }⟩
  apply eventually_all.mpr
  intro left
  let center : Space (mixedIntegerOrdinaryCount S) := mixedIntegerParameter 0
    (mixedBoundedWParameter S U.cut (C.layout (D.endpointLimit left)).2.2.1
      (C.layout (D.endpointLimit left)).2.2.2.1 (C.layout (D.endpointLimit left)).2.2.2.2.2)
  have hparam : Tendsto (fun n => ‖mixedIntegerParameter (A/D.endpointClock n left)
      (mixedBoundedWParameters C (D.endpointPoint n left))-center‖) atTop (𝓝 0) := by
    simpa only [center,MixedZeroSlopeEndpointData.endpointClock,sub_self,norm_zero] using!
      ((hlimits left).2.sub_const center).norm
  filter_upwards [hs,((hlimits left).1).eventually_gt_atTop (D.source left).room.thr,
    hparam.eventually (gt_mem_nhds (D.source left).room.pSlack_pos)] with n hn hq hpar
  apply (((D.source left).room.certificate (D.source left).positive).admitted _).mpr
  change (D.source left).room.thr < ((layerEquiv D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S)) (D.secondaryArguments A n left)).1 ∧
    ‖((layerEquiv D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S)) (D.secondaryArguments A n left)).2.1‖ < (D.source left).room.amp ∧
    ‖((layerEquiv D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S)) (D.secondaryArguments A n left)).2.2.1‖ < (D.source left).room.amp ∧
    |((layerEquiv D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S)) (D.secondaryArguments A n left)).2.2.2.1-0| < (D.source left).room.inRad ∧
    ‖((layerEquiv D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S)) (D.secondaryArguments A n left)).2.2.2.2-center‖ < (D.source left).room.pSlack
  simp only [MixedZeroSlopeEndpointData.secondaryArguments,ContinuousLinearEquiv.apply_symm_apply,sub_zero]
  exact ⟨hq,(hp n left).1.trans (half_lt_self (D.source left).room.amp_pos),
    (hp n left).2.trans (half_lt_self (D.source left).room.amp_pos),
    ((hn left).2 0 (by norm_num)).trans (half_lt_self (D.source left).room.inRad_pos),hpar⟩

end Hilbert16.RawPackets
