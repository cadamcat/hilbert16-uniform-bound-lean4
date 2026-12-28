import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedExistence
/-! # The actual undamped source is fixed before its reciprocal cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- The already selected actual state center is retained literally. Its
source and all numerical radii are chosen before the single fixed cut. -/
structure MixedUndampedPreparedSource {sequence : ℕ → Space a}
    (V : MixedUndampedInteriorCenter C sequence) (limit : Space a)
    (r : ℝ) (rates : MixedUndampedSlopeData S r) where
  parameter_bound : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack
  source : MixedUndampedMiddleSource
    (mixedUndampedRecenteredSpec S r rates V.center V.center_room
      (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small parameter_bound)
  cut : ℝ
  cut_positive : 0 < cut
  profiles : ∀ᶠ n in atTop,
    let x := sequence (V.subsequence n)
    let s := mixedReciprocalCut cut (C.layout x).1 (C.layout x).2.1
    ‖mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1‖ < source.room.amp/2 ∧
    ‖mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.2.1‖ < source.room.amp/2
  middle_states : ∀ᶠ n in atTop,
    let x := sequence (V.subsequence n)
    let s := mixedReciprocalCut cut (C.layout x).1 (C.layout x).2.1
    0 ≤ s ∧ s < 1/2 ∧ ∀ t ∈ Icc s (1-s), |K.solution x t-V.center| < source.room.inRad/2
  parameter_converges : Tendsto (fun n => (C.layout (sequence (V.subsequence n))).2.2.2.2.2)
    atTop (𝓝 (C.layout limit).2.2.2.2.2)
  parameter_margin : ∀ᶠ n in atTop,
    ‖(C.layout (sequence (V.subsequence n))).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖ < source.room.pSlack/2
  ratio_limit : Tendsto (fun n => (C.layout (sequence (V.subsequence n))).2.1/
    (C.layout (sequence (V.subsequence n))).1) atTop (𝓝 r)
  middle_length_large : Tendsto (fun n => mixedReciprocalMiddleLength cut
    (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1) atTop atTop
  middle_second_large : Tendsto (fun n => mixedReciprocalMiddleDamping cut
    (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1) atTop atTop

/-- Original admission, selected ordinary arguments and actual slope
construct the canonical source at the already chosen interior center.
One subsequent fixed cut gives half-margins for all profiles, the entire
old middle trajectory and the original ordinary parameters.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem mixed_undamped_prepare_source {sequence : ℕ → Space a}
    (V : MixedUndampedInteriorCenter C sequence) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (r : ℝ) (rates : MixedUndampedSlopeData S r)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) :
    Nonempty (MixedUndampedPreparedSource C V limit r rates) := by
  obtain ⟨hη,hbound⟩ := mixed_original_parameter_limit C sequence admitted limit converges
  let T := mixedUndampedRecenteredSpec S r rates V.center V.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small hbound
  obtain ⟨Q⟩ := mixed_undamped_middle_source_exists T rfl
  let σ := V.subsequence
  have hL := largeL.comp V.strictMono.tendsto_atTop
  have hW := largeW.comp V.strictMono.tendsto_atTop
  have hr := ratio.comp V.strictMono.tendsto_atTop
  have positive (n : ℕ) : 0 < (C.layout (sequence (σ n))).1 ∧ 0 < (C.layout (sequence (σ n))).2.1 :=
    ⟨((C.admitted _).mp (admitted (σ n))).1,((C.admitted _).mp (admitted (σ n))).2.1⟩
  obtain ⟨Bl,hBl,hleft⟩ := mixed_reciprocal_profiles_eventually_small S.left r C.amplitude (Q.room.amp/2)
    (half_pos Q.room.amp_pos) _ _ (fun n => (C.layout (sequence (σ n))).2.2.1) positive
    (fun n => ((C.admitted _).mp (admitted (σ n))).2.2.2.2.2.2.2.1.le) hr
    (mixed_rate_growth_of_limit_cases S.left r rates.nonnegative
      (fun hp => (rates.positive hp).1) (fun hz => (rates.zero hz).1))
  obtain ⟨Br,hBr,hright⟩ := mixed_reciprocal_profiles_eventually_small S.right r C.amplitude (Q.room.amp/2)
    (half_pos Q.room.amp_pos) _ _ (fun n => (C.layout (sequence (σ n))).2.2.2.1) positive
    (fun n => ((C.admitted _).mp (admitted (σ n))).2.2.2.2.2.2.2.2.1.le) hr
    (mixed_rate_growth_of_limit_cases S.right r rates.nonnegative
      (fun hp => (rates.positive hp).2) (fun hz => (rates.zero hz).2))
  obtain ⟨A₀,hA₀,hstates⟩ := V.interior (Q.room.inRad/2) (half_pos Q.room.inRad_pos)
  let A := max A₀ (max Bl Br)
  have hA₀A : A₀ ≤ A := le_max_left _ _
  have hBlA : Bl ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hBrA : Br ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 0 < A := hA₀.trans_le hA₀A
  have hparam := hη.comp V.strictMono.tendsto_atTop
  have hnorm : Tendsto (fun n => ‖(C.layout (sequence (σ n))).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,σ,sub_self,norm_zero] using
      (hparam.sub_const (C.layout limit).2.2.2.2.2).norm
  obtain ⟨hml,hmw⟩ := mixedReciprocalMiddle_large A _ _ positive hL hW
  refine ⟨⟨hbound,Q,A,hA,(hleft A hBlA).and (hright A hBrA),?_,hparam,
    hnorm.eventually (gt_mem_nhds (half_pos Q.room.pSlack_pos)),hr,hml,hmw⟩⟩
  have hcut := (mixedReciprocalCut_tendsto A _ _ hL hW).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [hstates,hcut] with n hn hs
  let x := sequence (σ n)
  let s := mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
  change s < 1/2 at hs
  have hb := mixedReciprocalCut_bounds A (C.layout x).1 (C.layout x).2.1 hA.le (positive n).1 (positive n).2
  change 0 ≤ s ∧ A ≤ (C.layout x).1*s ∧ A ≤ (C.layout x).2.1*s at hb
  refine ⟨hb.1,hs,?_⟩
  intro t ht
  apply hn t ⟨hb.1.trans ht.1,by linarith only [ht.2,hb.1]⟩
  · exact hA₀A.trans (hb.2.1.trans (mul_le_mul_of_nonneg_left ht.1 (positive n).1.le))
  · exact hA₀A.trans (hb.2.1.trans (mul_le_mul_of_nonneg_left
      (by linarith only [ht.2]) (positive n).1.le))

end Hilbert16.RawPackets
