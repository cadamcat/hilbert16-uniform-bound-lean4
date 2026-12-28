import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FastFactors
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.PhysicalCuts
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionBounds
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Uniform tails for the original additive fast profiles

The constants depend on the fixed signed powers and the original amplitude
bound. They are independent of the total action ratio and any later cut.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

private theorem action_point_geometry (q Q δ u : ℝ) (hq : 0 < q)
    (hQ : q ≤ Q) (hδ : |δ| < 1 / 4) (hu : u ∈ Icc (0 : ℝ) (Q - q)) :
    let w := q * boundedActionTime (δ, u / q) 1
    let p := q * boundedActionTime (δ, (Q - q) / q) 1
    q ≤ w ∧ w ≤ p ∧ 0 < p ∧ 3 * p ≤ 4 * Q ∧ 4 * Q ≤ 5 * p ∧
      w - q ≤ 2 * u ∧ p - w ≤ 2 * (Q - q - u) := by
  let w := q * boundedActionTime (δ, u / q) 1
  let p := q * boundedActionTime (δ, (Q - q) / q) 1
  change q ≤ w ∧ w ≤ p ∧ 0 < p ∧ 3 * p ≤ 4 * Q ∧ 4 * Q ≤ 5 * p ∧
    w - q ≤ 2 * u ∧ p - w ≤ 2 * (Q - q - u)
  have hqw := (additiveB_action_point_spec q δ u hq hδ hu.1).1
  have hqp := (additiveB_action_point_spec q δ (Q - q) hq hδ (sub_nonneg.mpr hQ)).1
  have hinc := additiveB_action_point_increment_bounds q δ u (Q - q) hq hδ hu.1 hu.2
  have hleft := (additiveB_action_point_increment_bounds q δ 0 u hq hδ (by norm_num) hu.1).2
  simp only [zero_div, boundedActionTime_zero δ 1 hδ, mul_one, sub_zero] at hleft
  have hb := boundedActionTime_bounds δ ((Q - q) / q) 1 hδ
    (div_nonneg (sub_nonneg.mpr hQ) hq.le) zero_le_one
  have hlo := mul_le_mul_of_nonneg_left hb.1 hq.le
  have hhi := mul_le_mul_of_nonneg_left hb.2 hq.le
  have hscale (c : ℝ) : q * (1 + c * ((Q - q) / q) * 1) = q + c * (Q - q) := by
    field_simp
  rw [hscale] at hlo
  rw [hscale] at hhi
  exact ⟨hqw, by linarith only [hinc.1], hq.trans_le hqp,
    by dsimp only [p]; linarith only [hhi, hq],
    by dsimp only [p]; linarith only [hlo, hq], hleft,
    by simpa only [sub_sub] using hinc.2⟩

/-- Every sufficiently large old inner clock has the same pair of fast
profile envelopes on its full action interval, without a ratio bound.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–767. -/
theorem original_fast_profile_bounds {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) :
    ∃ q₀ A : ℝ, 0 < A ∧ ∀ x ∈ K.domain, q₀ < (C.layout x).1 →
      ∀ u ∈ Icc (0 : ℝ) (additiveBActionLength C x),
        let (q, Q, δ, _, e, d, _, _) := C.layout x
        let v := additiveBActionPoint C x u
        ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-u / 2) ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤
          A * Real.exp (-(additiveBActionLength C x - u) / 2) := by
  let M : ℝ := (∑ j, |(S.leftPower j : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|
  have hMl : 0 ≤ ∑ j, |(S.leftPower j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMr : 0 ≤ ∑ j, |(S.rightPower j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := add_nonneg hMl hMr
  have hlM (j : Fin S.left.count) : |(S.leftPower j : ℝ)| ≤ M := by
    have hh := Finset.single_le_sum (f := fun j => |(S.leftPower j : ℝ)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    exact hh.trans (le_add_of_nonneg_right hMr)
  have hrM (j : Fin S.right.count) : |(S.rightPower j : ℝ)| ≤ M := by
    have hh := Finset.single_le_sum (f := fun j => |(S.rightPower j : ℝ)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    exact hh.trans (le_add_of_nonneg_left hMl)
  have heM : 1 ≤ Real.exp M := Real.one_le_exp hM
  have hA : 0 < C.amplitude * Real.exp M := mul_pos C.amplitude_positive (Real.exp_pos _)
  refine ⟨4 * (1 + M), C.amplitude * Real.exp M, hA, ?_⟩
  intro x hx hqM u hu
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have had := (C.admitted x).mp hx
  change C.threshold < (C.layout x).1 ∧ 4 * (C.layout x).1 < (C.layout x).2.1 ∧
    |(C.layout x).2.2.1| < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
    ‖(C.layout x).2.2.2.2.1‖ < C.amplitude ∧ ‖(C.layout x).2.2.2.2.2.1‖ < C.amplitude ∧
    |(C.layout x).2.2.2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
    ‖(C.layout x).2.2.2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack at had
  simp only [hl] at had hqM ⊢
  simp only [additiveBActionLength, hl] at hu ⊢
  have hq : 0 < q := lt_trans zero_lt_one (C.threshold_large.trans had.1)
  have hQ : 0 < Q := by linarith only [hq, had.2.1]
  have hδ : |δ| < 1 / 4 := had.2.2.1.trans
    (C.amplitude_small.trans_le (min_le_right _ _))
  have hg := action_point_geometry q Q δ u hq (by linarith only [had.2.1, hq]) hδ hu
  let v := q * boundedActionTime (δ, u / q) 1
  let p := q * boundedActionTime (δ, (Q - q) / q) 1
  have hv : additiveBActionPoint C x u = v := by simp only [additiveBActionPoint, hl, v]
  have hs : action q δ v = q + u := (additiveB_action_point_spec q δ u hq hδ hu.1).2
  rw [hv]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have hb := left_fast_factor_bound q v (S.leftPower j : ℝ) (S.left.weight j : ℝ)
      M u hq hg.1 (hlM j) (by exact_mod_cast S.left.positive j) hqM hu.1 hg.2.2.2.2.2.1
    have hej : |e j| ≤ C.amplitude :=
      (norm_le_pi_norm e j).trans had.2.2.2.2.1.le
    change |e j * (v / q) ^ (S.leftPower j : ℝ) *
      Real.exp (-(S.left.weight j : ℝ) * (action q δ v - q))| ≤ _
    rw [hs, add_sub_cancel_left, abs_mul, abs_mul, Real.abs_exp,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos (hq.trans_le hg.1) hq) _)]
    calc
      _ = |e j| * ((v / q) ^ (S.leftPower j : ℝ) *
          Real.exp (-(S.left.weight j : ℝ) * u)) := by ring
      _ ≤ C.amplitude * Real.exp (-u / 2) :=
        mul_le_mul hej hb
          (mul_nonneg (Real.rpow_pos_of_pos (div_pos (hq.trans_le hg.1) hq) _).le
            (Real.exp_pos _).le) C.amplitude_positive.le
      _ ≤ (C.amplitude * Real.exp M) * Real.exp (-u / 2) := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left heM C.amplitude_positive.le)
          (Real.exp_pos _).le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have hb := right_fast_factor_bound q Q p v (S.rightPower j : ℝ)
      (S.right.weight j : ℝ) M (Q - q - u) hq hQ hg.2.2.1 hg.1 hg.2.1
      hg.2.2.2.1 hg.2.2.2.2.1 (hrM j) (by exact_mod_cast S.right.positive j)
      hqM (sub_nonneg.mpr hu.2) hg.2.2.2.2.2.2
    have hdj : |d j| ≤ C.amplitude :=
      (norm_le_pi_norm d j).trans had.2.2.2.2.2.1.le
    change |d j * (v / Q) ^ (S.rightPower j : ℝ) *
      Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ v))| ≤ _
    rw [hs, show Q - (q + u) = Q - q - u by ring, abs_mul, abs_mul, Real.abs_exp,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos (hq.trans_le hg.1) hQ) _)]
    calc
      _ = |d j| * ((v / Q) ^ (S.rightPower j : ℝ) *
          Real.exp (-(S.right.weight j : ℝ) * (Q - q - u))) := by ring
      _ ≤ C.amplitude * (Real.exp M * Real.exp (-(Q - q - u) / 2)) :=
        mul_le_mul hdj hb
          (mul_nonneg (Real.rpow_pos_of_pos (div_pos (hq.trans_le hg.1) hQ) _).le
            (Real.exp_pos _).le) C.amplitude_positive.le
      _ = _ := by ring

/-- A divergent old inner clock eventually satisfies the same envelopes
simultaneously at every action point.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–767. -/
theorem eventual_fast_profile_bounds {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : ℕ → Space a)
    (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      ∀ u ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)),
        let (q, Q, δ, _, e, d, _, _) := C.layout (x n)
        let v := additiveBActionPoint C (x n) u
        ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-u / 2) ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤
          A * Real.exp (-(additiveBActionLength C (x n) - u) / 2) := by
  obtain ⟨q₀, A, hA, hb⟩ := original_fast_profile_bounds C
  refine ⟨A, hA, ?_⟩
  filter_upwards [hq.eventually_gt_atTop q₀] with n hn
  exact hb _ (hx n) hn

end Hilbert16.RawPackets.AdditiveBActionNormalization
