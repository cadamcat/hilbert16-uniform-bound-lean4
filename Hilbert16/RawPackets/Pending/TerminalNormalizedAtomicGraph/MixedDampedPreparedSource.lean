import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalEndpointLimits
/-! # One actual damped mixed source before a fixed reciprocal-clock cut -/

set_option autoImplicit false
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

/-- Original nonclock limits and both large clocks construct the actual
recentered damped source BEFORE choosing a cut. One cut then supplies
strict half-amplitude margins on the WHOLE old independent domain,
strict ordinary-parameter margins along the sequence and the endpoint
clock alternatives. No source, room or cut is an input.
Source: 08-mixed.tex:3–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem mixed_damped_original_prepared_source (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop) :
    Nonempty (MixedDampedPreparedSource C sequence limit) := by
  obtain ⟨hη,hbound⟩ := mixed_original_parameter_limit C sequence admitted limit converges
  obtain ⟨Q⟩ := mixed_damped_middle_source_exists
    (mixedRecenteredSpec S (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small hbound) hdamp
  have hdecay : Tendsto (fun A : ℝ => C.amplitude*Real.exp (-S.fastLower*A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,neg_mul,id_eq] using
      (tendsto_const_nhds (x := C.amplitude)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop S.fastLower_positive))
  obtain ⟨A,hA,hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (gt_mem_nhds (half_pos Q.room.amp_pos)))).exists
  have positive (n : ℕ) : 0 < (C.layout (sequence n)).1 ∧ 0 < (C.layout (sequence n)).2.1 :=
    ⟨((C.admitted _).mp (admitted n)).1,((C.admitted _).mp (admitted n)).2.1⟩
  have hnorm : Tendsto (fun n => ‖(C.layout (sequence n)).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖)
      atTop (𝓝 0) := by simpa only [sub_self,norm_zero] using (hη.sub_const (C.layout limit).2.2.2.2.2).norm
  obtain ⟨hml,hmw⟩ := mixedReciprocalMiddle_large A _ _ positive largeL largeW
  refine ⟨⟨hbound,Q,A,hA,hsmall,hη,hnorm.eventually (gt_mem_nhds (half_pos Q.room.pSlack_pos)),?_,
    mixedReciprocalCut_tendsto A _ _ largeL largeW,hml,hmw,
    mixed_reciprocal_endpoint_regime A hA _ _ positive ratio⟩⟩
  intro x hx
  have hb := mixed_damped_reciprocal_cut_profiles C hdamp A hA.le hx
  exact ⟨hb.1.trans_lt hsmall,hb.2.trans_lt hsmall⟩

end Hilbert16.RawPackets
