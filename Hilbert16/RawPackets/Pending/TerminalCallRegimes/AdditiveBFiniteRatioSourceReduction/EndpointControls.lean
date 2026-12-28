import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Limiting controls at the original physical endpoints

The signed slow amplitudes are selected before an action cut. The retained
source room gives a strict common profile margin at their limit.
Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

theorem action_point_zero {x : Space a} (hx : x ∈ K.domain) :
    additiveBActionPoint C x 0 = (C.layout x).1 := by
  have hd := (additiveB_admitted_action_ratio C hx).2.1
  simp only [additiveBActionPoint, zero_div, boundedActionTime_zero _ _ hd, mul_one]

theorem action_length_positive {x : Space a} (hx : x ∈ K.domain) :
    0 < additiveBActionLength C x := by
  have h := additiveB_admitted_action_ratio C hx
  have hratio := (lt_div_iff₀ h.1).mp h.2.2
  change 0 < (C.layout x).2.1 - (C.layout x).1
  linarith only [h.1, hratio]

/-- The final positive inverse is the physical endpoint of the old
certificate, including either sign of the logarithmic correction. -/
theorem action_point_end {x : Space a} (hx : x ∈ K.domain) :
    additiveBActionPoint C x (additiveBActionLength C x) = C.outerEndpoint x := by
  have hm := additiveB_admitted_action_ratio C hx
  have he := C.endpoint x hx
  change (C.layout x).1 < C.outerEndpoint x ∧
    action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) = (C.layout x).2.1 at he
  have hp := additiveB_action_point_spec (C.layout x).1 (C.layout x).2.2.1
    (additiveBActionLength C x) hm.1 hm.2.1 (action_length_positive C hx).le
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ (C.layout x).1 / 2 := by
    rw [abs_mul, abs_of_pos hm.1]
    nlinarith only [hm.1, hm.2.1]
  have hmono : StrictMonoOn (action (C.layout x).1 (C.layout x).2.2.1)
      (Ici (C.layout x).1) :=
    strictMonoOn_additiveAction _ _ hm.1 hγ
  apply hmono.injOn hp.1 he.1.le
  change action _ _ (additiveBActionPoint C x (additiveBActionLength C x)) = _
  rw [he.2]
  calc
    _ = (C.layout x).1 + additiveBActionLength C x := hp.2
    _ = (C.layout x).2.1 := by simp only [additiveBActionLength]; ring

/-- Each sign keeps its original large physical endpoint. -/
def endpointSlow (x : Space a) : Space S.slow.count :=
  let (q, Q, _, χ, _, _, _, _) := C.layout x
  fun i => if S.slow.exponent i < 0 then
    slowProfiles S.slow q Q (additiveBActionPoint C x 0) χ i
  else slowProfiles S.slow q Q (additiveBActionPoint C x (additiveBActionLength C x)) χ i

/-- Selecting coordinates from the two original endpoint profiles
preserves their common retained source bound. -/
theorem endpointSlow_room (hsource : AdditiveBSourceRoom C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧
      ∀ x ∈ K.domain, ‖endpointSlow C x‖ ≤ ρ := by
  obtain ⟨ρ, hρ, hρR, hb⟩ := hsource.1
  refine ⟨ρ, hρ, hρR, ?_⟩
  intro x hx
  have hb₀ := (hb x hx 0 (by simp)).1
  have hb₁ := (hb x hx 1 (by simp)).1
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + 0 * (C.outerEndpoint x - (C.layout x).1))
    (C.layout x).2.2.2.1‖ ≤ ρ at hb₀
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + 1 * (C.outerEndpoint x - (C.layout x).1))
    (C.layout x).2.2.2.1‖ ≤ ρ at hb₁
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl, zero_mul, add_zero, one_mul, add_sub_cancel] at hb₀ hb₁
  apply (pi_norm_le_iff_of_nonneg hρ.le).mpr
  intro i
  simp only [endpointSlow, hl]
  split_ifs
  · rw [action_point_zero C hx]
    simp only [hl]
    exact (norm_le_pi_norm _ i).trans hb₀
  · rw [action_point_end C hx]
    exact (norm_le_pi_norm _ i).trans hb₁

/-- One subsequence selects the old logarithmic, signed endpoint and
ordinary controls strictly inside their original analytic rooms. The
selection is independent of every later finite action cut. -/
theorem endpoint_controls_subsequence (hsource : AdditiveBSourceRoom C)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (δ : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension),
        |δ| < 1 / 4 ∧ ‖χ‖ < S.profileRadius ∧
        ‖η - S.parameterCenter‖ < S.parameterRadius ∧
        Tendsto (fun n => (C.layout (x (σ n))).2.2.1) atTop (𝓝 δ) ∧
        Tendsto (fun n => endpointSlow C (x (σ n))) atTop (𝓝 χ) ∧
        Tendsto (fun n => (C.layout (x (σ n))).2.2.2.2.2.2.2) atTop (𝓝 η) := by
  obtain ⟨ρ, hρ, hρR, hb⟩ := endpointSlow_room C hsource
  let f := fun n => ((C.layout (x n)).2.2.1,
    endpointSlow C (x n), (C.layout (x n)).2.2.2.2.2.2.2)
  let A := Icc (-C.amplitude) C.amplitude ×ˢ
    (Metric.closedBall (0 : Space S.slow.count) ρ ×ˢ
      Metric.closedBall S.parameterCenter C.parameterSlack)
  have hA : IsCompact A := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hf : ∀ n, f n ∈ A := by
    intro n
    have had := (C.admitted (x n)).mp (hx n)
    have hd : |(C.layout (x n)).2.2.1| < C.amplitude := had.2.2.1
    have hη : ‖(C.layout (x n)).2.2.2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack :=
      had.2.2.2.2.2.2.2
    exact ⟨⟨(abs_lt.mp hd).1.le, (abs_lt.mp hd).2.le⟩,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hb (x n) (hx n),
      by simpa only [Metric.mem_closedBall, dist_eq_norm] using hη.le⟩
  obtain ⟨p, hp, σ, hσ, hconv⟩ := hA.tendsto_subseq hf
  have hδlim : Tendsto (fun n => (f (σ n)).1) atTop (𝓝 p.1) := hconv.fst_nhds
  have hχlim : Tendsto (fun n => (f (σ n)).2.1) atTop (𝓝 p.2.1) := hconv.snd_nhds.fst_nhds
  have hηlim : Tendsto (fun n => (f (σ n)).2.2) atTop (𝓝 p.2.2) := hconv.snd_nhds.snd_nhds
  refine ⟨σ, hσ, p.1, p.2.1, p.2.2, ?_, ?_, ?_, hδlim, hχlim, hηlim⟩
  · have hδ : |p.1| ≤ C.amplitude := abs_le.mpr hp.1
    exact hδ.trans_lt (C.amplitude_small.trans_le (min_le_right _ _))
  · have hχ : ‖p.2.1‖ ≤ ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.1
    exact hχ.trans_lt hρR
  · have hη : ‖p.2.2 - S.parameterCenter‖ ≤ C.parameterSlack := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hp.2.2
    exact hη.trans_lt C.parameterSlack_small

end Hilbert16.RawPackets.AdditiveBActionNormalization
