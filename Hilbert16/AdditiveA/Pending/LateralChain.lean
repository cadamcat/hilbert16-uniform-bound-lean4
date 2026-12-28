import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.LateralPaths
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # Monotone chains from a vertex in the standard extended polygons -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Rewrite the standard constants (factor 9, slope 3, obstacle o = 1/128,
tilt t = 1/16, vertex radius 1/16); `1 < q`, `4 q < R`; `s := if upper then 1 else -1`,
start `v = ε 9R`, far vertex `-ε 9R`, `p* := -ε (9R - 1/32)` (a real point of the polygon).
Cases on `w`:
(a) `w` in the ball about `v`: `p = ![v, v, v, w]`; legs 0,1 are zero (first disjunct,
`ε re (w - v) ≤ ‖w - v‖`),
leg 2 is short (`‖w - v‖ < 1/16`, `ε re (w - γ) ≤ ‖w - γ‖ ≤ 1/16`).
(b) `w` in the far ball: `p = ![v, B, p*, w]` with `B := s t (9R - 1/32) I`; legs 0,1 have
slope ≤ 1 and move away from `v`, `ε re (w - p*) ≤ ‖w - p*‖ < 3/32`; leg 2 is short and
stays in the far ball (convex, contains `p*`).
(c) `w` in the polygon with `0 ≤ ε re w`: `p = ![v, w, w, w]` (legs 1, 2 are zero);
the segment from `v` lies in the polygon for `τ > 0`: with `γ = v + τ (w - v)`,
`|re γ| = 9R (1-τ) + τ |re w| < 9R`, `|im γ| = τ |im w| < 3 (9R - |re γ|)`, and
`s im γ - (o q - t |re γ|) ≥ (1 - τ) (9 R t - o q) > 0`; `‖w - v‖ ≤ |re| + |im| < 4 (9R - |re w|)`.
(d) `w` in the polygon with `ε re w < 0`: `p = ![v, B w, w, w]` with
`B w := s (s im w + t |re w|) I`; leg 0 as in (b) (`o q < s im B < 27 R`), leg 1 has slope `t`
and stays in the half-plane containing `w` and `B w`: `s im γ + t |re γ| = s im w + t |re w|`
and `|im γ| ≤ |im w| + (1 - τ) t |re w| < 3 (9R - τ |re w|)`. -/
private lemma polygon_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆ G.domain upper q R := by
  intro z hz
  exact Or.inl (Or.inl hz)

private lemma ball_v_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) :
    Metric.ball (((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius ⊆ G.domain upper q R := by
  intro z hz
  rcases hε with rfl | rfl
  · have : (((-1 * (G.factor * R) : ℝ) : ℂ)) = (-(G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [this] at hz
    exact Or.inl (Or.inr hz)
  · have : (((1 * (G.factor * R) : ℝ) : ℂ)) = ((G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [this] at hz
    exact Or.inr hz

private lemma ball_neg_v_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) :
    Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius ⊆ G.domain upper q R := by
  intro z hz
  rcases hε with rfl | rfl
  · have : (-(((-1 * (G.factor * R) : ℝ) : ℂ))) = ((G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [this] at hz
    exact Or.inr hz
  · have : (-(((1 * (G.factor * R) : ℝ) : ℂ))) = (-(G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [this] at hz
    exact Or.inl (Or.inr hz)

private lemma segment_in_ball {c p p' : ℂ} {r : ℝ} (hp : p ∈ Metric.ball c r)
    (hp' : p' ∈ Metric.ball c r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p + (τ : ℂ) * (p' - p) ∈ Metric.ball c r := by
  have hsum : (1 - τ) + τ = (1 : ℝ) := by ring
  have hconv : p + (τ : ℂ) * (p' - p) = (1 - τ) • p + τ • p' := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hconv]
  exact (convex_ball c r) hp hp' (sub_nonneg.mpr hτ.2) hτ.1 hsum

private lemma segment_in_ball_center {c p : ℂ} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ Metric.ball c r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    c + (τ : ℂ) * (p - c) ∈ Metric.ball c r := by
  have hc : c ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_self]
    exact hr
  exact segment_in_ball hc hp hτ

private lemma lateralLeg_refl (ε : ℝ) (w p : ℂ) (hw : ε * (w - p).re ≤ 3 / 32) :
    LateralLeg ε w p p := by
  right
  refine ⟨by norm_num, fun τ hτ => ?_⟩
  have : p + (τ : ℂ) * (p - p) = p := by ring
  rw [this]
  exact hw

private lemma lateralLeg_self (ε : ℝ) (w : ℂ) : LateralLeg ε w w w := by
  apply lateralLeg_refl
  have : (w - w).re = 0 := by simp
  rw [this, mul_zero]
  norm_num

private lemma lateralLeg_of_short {ε : ℝ} (hε : ε = -1 ∨ ε = 1) {w p : ℂ}
    (hdist : ‖w - p‖ ≤ 3 / 32) : LateralLeg ε w p w := by
  right
  refine ⟨hdist, fun τ hτ => ?_⟩
  have h1 : w - (p + (τ : ℂ) * (w - p)) = ((1 - τ : ℝ) : ℂ) * (w - p) := by
    push_cast; ring
  have h2 : (w - (p + (τ : ℂ) * (w - p))).re = (1 - τ) * (w - p).re := by
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h2]
  have h3 : ε * ((1 - τ) * (w - p).re) = (1 - τ) * (ε * (w - p).re) := by ring
  rw [h3]
  have hle : ε * (w - p).re ≤ 3 / 32 := by
    have h_abs : |ε * (w - p).re| ≤ ‖w - p‖ := by
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg]
        exact Complex.abs_re_le_norm _
      · rw [one_mul]
        exact Complex.abs_re_le_norm _
    exact (le_abs_self _).trans (h_abs.trans hdist)
  have h1_nonneg : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have h1_le_one : 1 - τ ≤ 1 := by linarith [hτ.1]
  rcases le_total 0 (ε * (w - p).re) with hsign | hsign
  · calc (1 - τ) * (ε * (w - p).re)
      _ ≤ 1 * (ε * (w - p).re) := mul_le_mul_of_nonneg_right h1_le_one hsign
      _ = ε * (w - p).re := one_mul _
      _ ≤ 3 / 32 := hle
  · have : (1 - τ) * (ε * (w - p).re) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1_nonneg hsign
    exact this.trans (by norm_num)

private lemma segment_re (v w : ℂ) (τ : ℝ) :
    (v + (τ : ℂ) * (w - v)).re = (1 - τ) * v.re + τ * w.re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma segment_im (v w : ℂ) (τ : ℝ) :
    (v + (τ : ℂ) * (w - v)).im = (1 - τ) * v.im + τ * w.im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul]
  ring

private lemma case_c_segment (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hre : 0 ≤ ε * w.re) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((ε * (G.factor * R) : ℝ) : ℂ) + (τ : ℂ) * (w - ((ε * (G.factor * R) : ℝ) : ℂ)) ∈
      G.domain upper q R := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  change v + (τ : ℂ) * (w - v) ∈ G.domain upper q R
  have hv_re : v.re = ε * (G.factor * R) := by
    simp only [v, Complex.ofReal_re]
  have hv_im : v.im = 0 := by
    simp only [v, Complex.ofReal_im]
  have hq_pos : 0 < q := by
    have : 1 < G.threshold := G.threshold_large
    linarith
  have hR_pos : 0 < R := by linarith
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
  · have h0 : v + ((0 : ℝ) : ℂ) * (w - v) = v := by push_cast; ring
    rw [h0]
    apply ball_v_subset_domain G upper q R ε hε
    rw [Metric.mem_ball, dist_self]
    exact G.vertexRadius_positive
  · apply polygon_subset_domain
    rw [additivePolygon, Set.mem_ofPred_eq]
    rw [h_fact, h_slope, h_tilt, h_obst] at hw ⊢
    rw [additivePolygon, Set.mem_ofPred_eq] at hw
    rcases hw with ⟨hw_re_gt, hw_re_lt, hw_im, hw_obst⟩
    have hw_re_gt' : -(9 * R) < w.re := by linarith [hw_re_gt]
    have h_abs_w_lt : |w.re| < 9 * R := abs_lt.mpr ⟨hw_re_gt', hw_re_lt⟩
    have hγ_re := segment_re v w τ
    have hγ_im := segment_im v w τ
    rw [hv_re, h_fact] at hγ_re
    rw [hv_im] at hγ_im
    have h_im_zero : (1 - τ) * 0 = 0 := mul_zero _
    rw [h_im_zero, zero_add] at hγ_im
    have hε_sq : ε * ε = 1 := by
      rcases hε with rfl | rfl <;> norm_num
    have h_abs_ε : ∀ x, |ε * x| = |x| := by
      intro x
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg]
      · rw [one_mul]
    have h_abs_w_re : |w.re| = ε * w.re := by
      have : ε * w.re = |ε * w.re| := (abs_of_nonneg hre).symm
      rw [h_abs_ε] at this
      exact this.symm
    have h_w_re_lt : ε * w.re < 9 * R := by
      rw [← h_abs_w_re]
      exact h_abs_w_lt
    have h_eps_γ_re : ε * (v + (τ : ℂ) * (w - v)).re = (1 - τ) * (9 * R) + τ * (ε * w.re) := by
      rw [hγ_re]
      calc ε * ((1 - τ) * (ε * (9 * R)) + τ * w.re)
        _ = (1 - τ) * (ε * ε * (9 * R)) + τ * (ε * w.re) := by ring
        _ = (1 - τ) * (9 * R) + τ * (ε * w.re) := by rw [hε_sq, one_mul]
    have h_pos_γ_re : 0 ≤ ε * (v + (τ : ℂ) * (w - v)).re := by
      rw [h_eps_γ_re]
      have : 0 ≤ (1 - τ) * (9 * R) := mul_nonneg (by linarith [hτ.2]) (by linarith)
      have : 0 ≤ τ * (ε * w.re) := mul_nonneg (le_of_lt hτ0) hre
      positivity
    have h_abs_γ_re : |(v + (τ : ℂ) * (w - v)).re| = (1 - τ) * (9 * R) + τ * (ε * w.re) := by
      have h1 : |ε * (v + (τ : ℂ) * (w - v)).re| = ε * (v + (τ : ℂ) * (w - v)).re :=
        abs_of_nonneg h_pos_γ_re
      rw [h_abs_ε] at h1
      rw [h1, h_eps_γ_re]
    have h_re_bound : |(v + (τ : ℂ) * (w - v)).re| < 9 * R := by
      rw [h_abs_γ_re]
      calc (1 - τ) * (9 * R) + τ * (ε * w.re)
        _ < (1 - τ) * (9 * R) + τ * (9 * R) := by
          have := mul_lt_mul_of_pos_left h_w_re_lt hτ0
          linarith
        _ = 9 * R := by ring
    have h_re1 : -9 * R < (v + (τ : ℂ) * (w - v)).re := by
      have := (abs_lt.mp h_re_bound).1
      linarith [this]
    have h_re2 : (v + (τ : ℂ) * (w - v)).re < 9 * R := by
      have := (abs_lt.mp h_re_bound).2
      linarith [this]
    have h_im_bound : |(v + (τ : ℂ) * (w - v)).im| < 3 * (9 * R - |(v + (τ : ℂ) * (w - v)).re|) := by
      rw [hγ_im, h_abs_γ_re, abs_mul, abs_of_pos hτ0]
      have h_diff : 9 * R - ((1 - τ) * (9 * R) + τ * (ε * w.re)) = τ * (9 * R - ε * w.re) := by ring
      rw [h_diff]
      have hw_im' : |w.im| < 3 * (9 * R - ε * w.re) := by
        rwa [h_abs_w_re] at hw_im
      calc τ * |w.im|
        _ < τ * (3 * (9 * R - ε * w.re)) := mul_lt_mul_of_pos_left hw_im' hτ0
        _ = 3 * (τ * (9 * R - ε * w.re)) := by ring
    have h_obst_bound : 1 / 128 * q - 1 / 16 * |(v + (τ : ℂ) * (w - v)).re| <
        if upper = true then (v + (τ : ℂ) * (w - v)).im else -(v + (τ : ℂ) * (w - v)).im := by
      rw [hγ_im, h_abs_γ_re]
      have h_cases_im : (if upper = true then τ * w.im else -(τ * w.im)) =
          τ * (if upper = true then w.im else -w.im) := by
        by_cases hu : upper = true <;> simp [hu]
      rw [h_cases_im]
      have hq_R : 1 / 128 * q - 9 * R / 16 ≤ 0 := by linarith [hR, hq_pos]
      have hA : (1 - τ) * (1 / 128 * q - 9 * R / 16) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hτ.2]) hq_R
      have h_w_obst : 1 / 128 * q - 1 / 16 * (ε * w.re) <
          (if upper = true then w.im else -w.im) := by
        rwa [h_abs_w_re] at hw_obst
      have hB : τ * (1 / 128 * q - 1 / 16 * (ε * w.re)) < τ * (if upper = true then w.im else -w.im) :=
        mul_lt_mul_of_pos_left h_w_obst hτ0
      calc 1 / 128 * q - 1 / 16 * ((1 - τ) * (9 * R) + τ * (ε * w.re))
        _ = (1 - τ) * (1 / 128 * q - 9 * R / 16) + τ * (1 / 128 * q - 1 / 16 * (ε * w.re)) := by ring
        _ ≤ 0 + τ * (1 / 128 * q - 1 / 16 * (ε * w.re)) := add_le_add hA (le_refl _)
        _ = τ * (1 / 128 * q - 1 / 16 * (ε * w.re)) := zero_add _
        _ < τ * (if upper = true then w.im else -w.im) := hB
    have h_res : -9 * R < (v + (τ : ℂ) * (w - v)).re ∧ (v + (τ : ℂ) * (w - v)).re < 9 * R ∧
        |(v + (τ : ℂ) * (w - v)).im| < 3 * (9 * R - |(v + (τ : ℂ) * (w - v)).re|) ∧
        1 / 128 * q - 1 / 16 * |(v + (τ : ℂ) * (w - v)).re| <
          if upper = true then (v + (τ : ℂ) * (w - v)).im else -(v + (τ : ℂ) * (w - v)).im :=
      ⟨h_re1, h_re2, h_im_bound, h_obst_bound⟩
    simpa only [v, h_fact] using h_res

private lemma case_c_leg (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hre : 0 ≤ ε * w.re) :
    LateralLeg ε w (((ε * (G.factor * R) : ℝ) : ℂ)) w := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have hv_re : v.re = ε * (G.factor * R) := by
    simp only [v, Complex.ofReal_re]
  have hv_im : v.im = 0 := by
    simp only [v, Complex.ofReal_im]
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  rw [additivePolygon, Set.mem_ofPred_eq, h_fact, h_slope] at hw
  rcases hw with ⟨hw_re_gt, hw_re_lt, hw_im, hw_obst⟩
  have hw_re_gt' : -(9 * R) < w.re := by linarith [hw_re_gt]
  have h_abs_w_lt : |w.re| < 9 * R := abs_lt.mpr ⟨hw_re_gt', hw_re_lt⟩
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have h_abs_ε : ∀ x, |ε * x| = |x| := by
    intro x
    rcases hε with rfl | rfl
    · rw [neg_one_mul, abs_neg]
    · rw [one_mul]
  have h_abs_w_re : |w.re| = ε * w.re := by
    have : ε * w.re = |ε * w.re| := (abs_of_nonneg hre).symm
    rw [h_abs_ε] at this
    exact this.symm
  left
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.sub_re, hv_re, h_fact]
    calc ε * (w.re - ε * (9 * R))
      _ = ε * w.re - ε * ε * (9 * R) := by ring
      _ = ε * w.re - 9 * R := by rw [hε_sq, one_mul]
      _ ≤ 0 := by
        have : ε * w.re = |w.re| := h_abs_w_re.symm
        rw [this]
        linarith [h_abs_w_lt]
  · have h1 : (w - v).re = w.re - ε * (9 * R) := by rw [Complex.sub_re, hv_re, h_fact]
    have h2 : (w - v).im = w.im := by rw [Complex.sub_im, hv_im, sub_zero]
    have h_abs_re : |(w - v).re| = 9 * R - ε * w.re := by
      rw [h1]
      have : ε * (w.re - ε * (9 * R)) = ε * w.re - 9 * R := by
        calc ε * (w.re - ε * (9 * R))
          _ = ε * w.re - ε * ε * (9 * R) := by ring
          _ = ε * w.re - 9 * R := by rw [hε_sq, one_mul]
      have h_abs_eq : |w.re - ε * (9 * R)| = |ε * (w.re - ε * (9 * R))| := (h_abs_ε _).symm
      rw [h_abs_eq, this, abs_sub_comm]
      apply abs_of_nonneg
      have : ε * w.re = |w.re| := h_abs_w_re.symm
      rw [this]
      linarith [h_abs_w_lt]
    calc ‖w - v‖
      _ ≤ |(w - v).re| + |(w - v).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(w - v).re| + |w.im| := by rw [h2]
      _ ≤ |(w - v).re| + 3 * (9 * R - |w.re|) := by linarith [hw_im]
      _ = (9 * R - ε * w.re) + 3 * (9 * R - ε * w.re) := by rw [h_abs_re, h_abs_w_re]
      _ = 4 * (9 * R - ε * w.re) := by ring
      _ = 4 * |(w - v).re| := by rw [← h_abs_re]
  · have : (w - w).re = 0 := by simp
    rw [this, mul_zero]
    norm_num

private lemma lateral_chain_polygon_near (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hre : 0 ≤ ε * w.re) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3, (∀ τ ∈ Icc (0 : ℝ) 1,
        p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R) ∧
        LateralLeg ε w (p k.castSucc) (p k.succ) := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  use ![v, w, w, w]
  refine ⟨rfl, rfl, ?_⟩
  have hw_domain : w ∈ G.domain upper q R := polygon_subset_domain G upper q R hw
  have h_leg_zero : LateralLeg ε w w w := lateralLeg_self ε w
  have h_leg0 : LateralLeg ε w v w := case_c_leg G hG upper q R ε hε w hw hre
  intro k
  fin_cases k
  · dsimp
    refine ⟨fun τ hτ => case_c_segment G hG upper q R ε hq hR hε w hw hre hτ, h_leg0⟩
  · dsimp
    refine ⟨fun τ _ => ?_, h_leg_zero⟩
    have : w + (τ : ℂ) * (w - w) = w := by ring
    rwa [this]
  · dsimp
    refine ⟨fun τ _ => ?_, h_leg_zero⟩
    have : w + (τ : ℂ) * (w - w) = w := by ring
    rwa [this]

private def B_pt (upper : Bool) (w : ℂ) : ℂ :=
  (((if upper then (1 : ℝ) else -1) * ((if upper then w.im else -w.im) + 1 / 16 * |w.re|) : ℝ) : ℂ) * Complex.I

private lemma B_pt_re (upper : Bool) (w : ℂ) : (B_pt upper w).re = 0 := by
  simp only [B_pt, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private lemma B_pt_im (upper : Bool) (w : ℂ) :
    (B_pt upper w).im = (if upper then (1 : ℝ) else -1) * ((if upper then w.im else -w.im) + 1 / 16 * |w.re|) := by
  simp only [B_pt, Complex.mul_I_im, Complex.ofReal_re]

private lemma B_pt_im_cases (upper : Bool) (w : ℂ) :
    (if upper = true then (B_pt upper w).im else -(B_pt upper w).im) =
      (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| := by
  rw [B_pt_im]
  cases upper <;> dsimp <;> ring

private lemma B_pt_im_abs (upper : Bool) (w : ℂ)
    (hw_obst : 0 < (if upper = true then w.im else -w.im) + 1 / 16 * |w.re|) :
    |(B_pt upper w).im| = (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| := by
  rw [B_pt_im]
  cases upper
  · dsimp at *
    rw [abs_mul, abs_neg, abs_one, one_mul]
    exact abs_of_pos hw_obst
  · dsimp at *
    rw [one_mul]
    exact abs_of_pos hw_obst

private lemma B_pt_im_sub (upper : Bool) (w : ℂ) :
    |(w - B_pt upper w).im| = 1 / 16 * |w.re| := by
  rw [Complex.sub_im, B_pt_im]
  cases upper
  · dsimp
    have : w.im - -1 * (-w.im + 1 / 16 * |w.re|) = 1 / 16 * |w.re| := by ring
    rw [this]
    exact abs_of_nonneg (by positivity)
  · dsimp
    have : w.im - 1 * (w.im + 1 / 16 * |w.re|) = -(1 / 16 * |w.re|) := by ring
    rw [this, abs_neg]
    exact abs_of_nonneg (by positivity)

private lemma B_pt_segment0 (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((ε * (G.factor * R) : ℝ) : ℂ) + (τ : ℂ) * (B_pt upper w - ((ε * (G.factor * R) : ℝ) : ℂ)) ∈
      G.domain upper q R := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  change v + (τ : ℂ) * (B_pt upper w - v) ∈ G.domain upper q R
  have hv_re : v.re = ε * (G.factor * R) := by
    simp only [v, Complex.ofReal_re]
  have hv_im : v.im = 0 := by
    simp only [v, Complex.ofReal_im]
  have hq_pos : 0 < q := by
    have : 1 < G.threshold := G.threshold_large
    linarith
  have hR_pos : 0 < R := by linarith
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
  · have h0 : v + ((0 : ℝ) : ℂ) * (B_pt upper w - v) = v := by push_cast; ring
    rw [h0]
    apply ball_v_subset_domain G upper q R ε hε
    rw [Metric.mem_ball, dist_self]
    exact G.vertexRadius_positive
  · apply polygon_subset_domain
    rw [additivePolygon, Set.mem_ofPred_eq]
    rw [h_fact, h_slope, h_tilt, h_obst] at hw ⊢
    rw [additivePolygon, Set.mem_ofPred_eq] at hw
    rcases hw with ⟨hw_re_gt, hw_re_lt, hw_im, hw_obst⟩
    have h_abs_ε : ∀ x, |ε * x| = |x| := by
      intro x
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg]
      · rw [one_mul]
    have hγ_re := segment_re v (B_pt upper w) τ
    have hγ_im := segment_im v (B_pt upper w) τ
    rw [hv_re, B_pt_re, h_fact] at hγ_re
    rw [hv_im] at hγ_im
    have h_re_zero : τ * 0 = 0 := mul_zero _
    rw [h_re_zero, add_zero] at hγ_re
    have h_im_zero : (1 - τ) * 0 = 0 := mul_zero _
    rw [h_im_zero, zero_add] at hγ_im
    have h_abs_γ_re : |(v + (τ : ℂ) * (B_pt upper w - v)).re| = (1 - τ) * (9 * R) := by
      rw [hγ_re]
      have : (1 - τ) * (ε * (9 * R)) = ε * ((1 - τ) * (9 * R)) := by ring
      rw [this, h_abs_ε]
      exact abs_of_nonneg (mul_nonneg (by linarith [hτ.2]) (by linarith))
    have h_re_bound : |(v + (τ : ℂ) * (B_pt upper w - v)).re| < 9 * R := by
      rw [h_abs_γ_re]
      have : (1 - τ) * (9 * R) < 1 * (9 * R) := mul_lt_mul_of_pos_right (by linarith [hτ0]) (by linarith)
      linarith
    have h_re1 : -9 * R < (v + (τ : ℂ) * (B_pt upper w - v)).re := by
      have := (abs_lt.mp h_re_bound).1
      linarith [this]
    have h_re2 : (v + (τ : ℂ) * (B_pt upper w - v)).re < 9 * R := by
      have := (abs_lt.mp h_re_bound).2
      linarith [this]
    have h_s_im : (if upper = true then w.im else -w.im) ≤ |w.im| := by
      cases upper
      · dsimp; exact neg_le_abs _
      · dsimp; exact le_abs_self _
    have hY_lt : (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| < 27 * R := by
      calc (if upper = true then w.im else -w.im) + 1 / 16 * |w.re|
        _ ≤ |w.im| + 1 / 16 * |w.re| := add_le_add h_s_im (le_refl _)
        _ < 3 * (9 * R - |w.re|) + 1 / 16 * |w.re| := by linarith [hw_im]
        _ = 27 * R - (47 / 16) * |w.re| := by ring
        _ ≤ 27 * R := by linarith [abs_nonneg w.re]
    have hY_pos : 0 < (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| := by
      linarith [hw_obst, hq_pos]
    have h_abs_B := B_pt_im_abs upper w hY_pos
    have h_im_bound : |(v + (τ : ℂ) * (B_pt upper w - v)).im| < 3 * (9 * R - |(v + (τ : ℂ) * (B_pt upper w - v)).re|) := by
      rw [hγ_im, h_abs_γ_re, abs_mul, abs_of_pos hτ0, h_abs_B]
      have h_diff : 9 * R - (1 - τ) * (9 * R) = τ * (9 * R) := by ring
      rw [h_diff]
      calc τ * ((if upper = true then w.im else -w.im) + 1 / 16 * |w.re|)
        _ < τ * (27 * R) := mul_lt_mul_of_pos_left hY_lt hτ0
        _ = 3 * (τ * (9 * R)) := by ring
    have h_obst_bound : 1 / 128 * q - 1 / 16 * |(v + (τ : ℂ) * (B_pt upper w - v)).re| <
        if upper = true then (v + (τ : ℂ) * (B_pt upper w - v)).im else -(v + (τ : ℂ) * (B_pt upper w - v)).im := by
      rw [hγ_im, h_abs_γ_re]
      have h_cases_im : (if upper = true then τ * (B_pt upper w).im else -(τ * (B_pt upper w).im)) =
          τ * (if upper = true then (B_pt upper w).im else -(B_pt upper w).im) := by
        by_cases hu : upper = true <;> simp [hu]
      rw [h_cases_im, B_pt_im_cases]
      have hq_R : 1 / 128 * q - 9 * R / 16 ≤ 0 := by linarith [hR, hq_pos]
      have hA : (1 - τ) * (1 / 128 * q - 9 * R / 16) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hτ.2]) hq_R
      have hw_obst' : 1 / 128 * q < (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| := by
        linarith [hw_obst]
      have hB : τ * (1 / 128 * q) < τ * ((if upper = true then w.im else -w.im) + 1 / 16 * |w.re|) :=
        mul_lt_mul_of_pos_left hw_obst' hτ0
      calc 1 / 128 * q - 1 / 16 * ((1 - τ) * (9 * R))
        _ = (1 - τ) * (1 / 128 * q - 9 * R / 16) + τ * (1 / 128 * q) := by ring
        _ ≤ 0 + τ * (1 / 128 * q) := add_le_add hA (le_refl _)
        _ = τ * (1 / 128 * q) := zero_add _
        _ < τ * ((if upper = true then w.im else -w.im) + 1 / 16 * |w.re|) := hB
    have h_res : -9 * R < (v + (τ : ℂ) * (B_pt upper w - v)).re ∧ (v + (τ : ℂ) * (B_pt upper w - v)).re < 9 * R ∧
        |(v + (τ : ℂ) * (B_pt upper w - v)).im| < 3 * (9 * R - |(v + (τ : ℂ) * (B_pt upper w - v)).re|) ∧
        1 / 128 * q - 1 / 16 * |(v + (τ : ℂ) * (B_pt upper w - v)).re| <
          if upper = true then (v + (τ : ℂ) * (B_pt upper w - v)).im else -(v + (τ : ℂ) * (B_pt upper w - v)).im :=
      ⟨h_re1, h_re2, h_im_bound, h_obst_bound⟩
    simpa only [v, h_fact] using h_res

private lemma B_pt_leg0 (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) (w w' : ℂ)
    (hw' : w' ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hre : ε * (w - B_pt upper w').re ≤ 3 / 32) :
    LateralLeg ε w (((ε * (G.factor * R) : ℝ) : ℂ)) (B_pt upper w') := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have hv_re : v.re = ε * (G.factor * R) := by
    simp only [v, Complex.ofReal_re]
  have hv_im : v.im = 0 := by
    simp only [v, Complex.ofReal_im]
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
  rw [additivePolygon, Set.mem_ofPred_eq, h_fact, h_slope, h_tilt, h_obst] at hw'
  rcases hw' with ⟨hw'_re_gt, hw'_re_lt, hw'_im, hw'_obst⟩
  have hq_pos : 0 < q := by
    have : 1 < G.threshold := G.threshold_large
    linarith
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have h_abs_ε : ∀ x, |ε * x| = |x| := by
    intro x
    rcases hε with rfl | rfl
    · rw [neg_one_mul, abs_neg]
    · rw [one_mul]
  have h_s_im : (if upper = true then w'.im else -w'.im) ≤ |w'.im| := by
    cases upper
    · dsimp; exact neg_le_abs _
    · dsimp; exact le_abs_self _
  have hY_lt : (if upper = true then w'.im else -w'.im) + 1 / 16 * |w'.re| < 27 * R := by
    calc (if upper = true then w'.im else -w'.im) + 1 / 16 * |w'.re|
      _ ≤ |w'.im| + 1 / 16 * |w'.re| := add_le_add h_s_im (le_refl _)
      _ < 3 * (9 * R - |w'.re|) + 1 / 16 * |w'.re| := by linarith [hw'_im]
      _ = 27 * R - (47 / 16) * |w'.re| := by ring
      _ ≤ 27 * R := by linarith [abs_nonneg w'.re]
  have hY_pos : 0 < (if upper = true then w'.im else -w'.im) + 1 / 16 * |w'.re| := by
    linarith [hw'_obst, hq_pos]
  have h_abs_B := B_pt_im_abs upper w' hY_pos
  left
  refine ⟨?_, ?_, hre⟩
  · rw [Complex.sub_re, B_pt_re, hv_re, h_fact]
    calc ε * (0 - ε * (9 * R))
      _ = - (ε * ε * (9 * R)) := by ring
      _ = - (9 * R) := by rw [hε_sq, one_mul]
      _ ≤ 0 := by linarith [G.threshold_large, hq_pos]
  · have h1 : (B_pt upper w' - v).re = - (ε * (9 * R)) := by
      rw [Complex.sub_re, B_pt_re, hv_re, h_fact, zero_sub]
    have h2 : (B_pt upper w' - v).im = (B_pt upper w').im := by
      rw [Complex.sub_im, hv_im, sub_zero]
    have h_abs_re : |(B_pt upper w' - v).re| = 9 * R := by
      rw [h1, abs_neg]
      have : ε * (9 * R) = ε * (9 * R) := rfl
      rw [h_abs_ε]
      exact abs_of_pos (by linarith [G.threshold_large, hq_pos])
    refine le_of_lt ?_
    calc ‖B_pt upper w' - v‖
      _ ≤ |(B_pt upper w' - v).re| + |(B_pt upper w' - v).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = 9 * R + |(B_pt upper w').im| := by rw [h2, h_abs_re]
      _ = 9 * R + ((if upper = true then w'.im else -w'.im) + 1 / 16 * |w'.re|) := by rw [h_abs_B]
      _ < 9 * R + 27 * R := by linarith [hY_lt]
      _ = 4 * (9 * R) := by ring
      _ = 4 * |(B_pt upper w' - v).re| := by rw [h_abs_re]

private lemma B_pt_segment1 (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    B_pt upper w + (τ : ℂ) * (w - B_pt upper w) ∈ G.domain upper q R := by
  have hq_pos : 0 < q := by
    have : 1 < G.threshold := G.threshold_large
    linarith
  have hR_pos : 0 < R := by linarith
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
  apply polygon_subset_domain
  rw [additivePolygon, Set.mem_ofPred_eq]
  rw [h_fact, h_slope, h_tilt, h_obst] at hw ⊢
  rw [additivePolygon, Set.mem_ofPred_eq] at hw
  rcases hw with ⟨hw_re_gt, hw_re_lt, hw_im, hw_obst⟩
  have hw_re_gt' : -(9 * R) < w.re := by linarith [hw_re_gt]
  have h_abs_w_lt : |w.re| < 9 * R := abs_lt.mpr ⟨hw_re_gt', hw_re_lt⟩
  have hγ_re := segment_re (B_pt upper w) w τ
  have hγ_im := segment_im (B_pt upper w) w τ
  rw [B_pt_re] at hγ_re
  have : (1 - τ) * 0 = 0 := mul_zero _
  rw [this, zero_add] at hγ_re
  have h_abs_γ_re : |(B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).re| = τ * |w.re| := by
    rw [hγ_re, abs_mul, abs_of_nonneg hτ.1]
  have h_re_bound : |(B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).re| < 9 * R := by
    rw [h_abs_γ_re]
    calc τ * |w.re|
      _ ≤ 1 * |w.re| := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg _)
      _ = |w.re| := one_mul _
      _ < 9 * R := h_abs_w_lt
  have h_re1 : -9 * R < (B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).re := by
    have := (abs_lt.mp h_re_bound).1
    linarith [this]
  have h_re2 : (B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).re < 9 * R := by
    have := (abs_lt.mp h_re_bound).2
    linarith [this]
  have h_s_im : (if upper = true then w.im else -w.im) ≤ |w.im| := by
    cases upper
    · dsimp; exact neg_le_abs _
    · dsimp; exact le_abs_self _
  have hY_lt : (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| < 27 * R := by
    calc (if upper = true then w.im else -w.im) + 1 / 16 * |w.re|
      _ ≤ |w.im| + 1 / 16 * |w.re| := add_le_add h_s_im (le_refl _)
      _ < 3 * (9 * R - |w.re|) + 1 / 16 * |w.re| := by linarith [hw_im]
      _ = 27 * R - (47 / 16) * |w.re| := by ring
      _ ≤ 27 * R := by linarith [abs_nonneg w.re]
  have hY_pos : 0 < (if upper = true then w.im else -w.im) + 1 / 16 * |w.re| := by
    linarith [hw_obst, hq_pos]
  have h_abs_B := B_pt_im_abs upper w hY_pos
  have h_obst_bound : 1 / 128 * q - 1 / 16 * |(B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).re| <
      if upper = true then (B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).im
      else -(B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).im := by
    rw [hγ_im, h_abs_γ_re]
    have h_cases_im : (if upper = true then (1 - τ) * (B_pt upper w).im + τ * w.im
        else -((1 - τ) * (B_pt upper w).im + τ * w.im)) =
        (1 - τ) * (if upper = true then (B_pt upper w).im else -(B_pt upper w).im) +
        τ * (if upper = true then w.im else -w.im) := by
      cases upper
      case false => dsimp; ring
      case true => rfl
    rw [h_cases_im, B_pt_im_cases]
    have h_eq : (1 - τ) * ((if upper = true then w.im else -w.im) + 1 / 16 * |w.re|) +
        τ * (if upper = true then w.im else -w.im) =
        ((if upper = true then w.im else -w.im) + 1 / 16 * |w.re|) - 1 / 16 * (τ * |w.re|) := by ring
    rw [h_eq]
    linarith [hw_obst]
  have h_im_bound : |(B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).im| <
      3 * (9 * R - |(B_pt upper w + (τ : ℂ) * (w - B_pt upper w)).re|) := by
    rw [hγ_im, h_abs_γ_re]
    have h_tri : |(1 - τ) * (B_pt upper w).im + τ * w.im| ≤
        (1 - τ) * |(B_pt upper w).im| + τ * |w.im| := by
      calc |(1 - τ) * (B_pt upper w).im + τ * w.im|
        _ ≤ |(1 - τ) * (B_pt upper w).im| + |τ * w.im| := abs_add_le _ _
        _ = |1 - τ| * |(B_pt upper w).im| + |τ| * |w.im| := by rw [abs_mul, abs_mul]
        _ = (1 - τ) * |(B_pt upper w).im| + τ * |w.im| := by
          rw [abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1]
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
    · simp only [sub_self, zero_mul, zero_add, one_mul] at h_tri ⊢
      linarith [hw_im]
    · have h_pos_1 : 0 < 1 - τ := by linarith
      have h_term1 := mul_lt_mul_of_pos_left hY_lt h_pos_1
      have h_term2 : τ * |w.im| ≤ τ * (3 * (9 * R - |w.re|)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hw_im) hτ.1
      have h_sum : (1 - τ) * |(B_pt upper w).im| + τ * |w.im| < 3 * (9 * R - τ * |w.re|) := by
        rw [h_abs_B]
        calc (1 - τ) * ((if upper = true then w.im else -w.im) + 1 / 16 * |w.re|) + τ * |w.im|
          _ < (1 - τ) * (27 * R) + τ * (3 * (9 * R - |w.re|)) := add_lt_add_of_lt_of_le h_term1 h_term2
          _ = 3 * (9 * R - τ * |w.re|) := by ring
      exact lt_of_le_of_lt h_tri h_sum
  exact ⟨h_re1, h_re2, h_im_bound, h_obst_bound⟩

private lemma B_pt_leg1 (upper : Bool) (ε : ℝ) (w w' : ℂ)
    (hre' : ε * w'.re ≤ 0) (hdiff : ε * (w - w').re ≤ 3 / 32) :
    LateralLeg ε w (B_pt upper w') w' := by
  left
  refine ⟨?_, ?_, hdiff⟩
  · rw [Complex.sub_re, B_pt_re, sub_zero]
    exact hre'
  · have h1 : (w' - B_pt upper w').re = w'.re := by rw [Complex.sub_re, B_pt_re, sub_zero]
    have h2 := B_pt_im_sub upper w'
    calc ‖w' - B_pt upper w'‖
      _ ≤ |(w' - B_pt upper w').re| + |(w' - B_pt upper w').im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |w'.re| + 1 / 16 * |w'.re| := by rw [h1, h2]
      _ = (17 / 16) * |w'.re| := by ring
      _ ≤ 4 * |w'.re| := by linarith [abs_nonneg w'.re]
      _ = 4 * |(w' - B_pt upper w').re| := by rw [h1]

private lemma lateral_chain_polygon_far (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hre : ε * w.re ≤ 0) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3, (∀ τ ∈ Icc (0 : ℝ) 1,
        p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R) ∧
        LateralLeg ε w (p k.castSucc) (p k.succ) := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  let B : ℂ := B_pt upper w
  use ![v, B, w, w]
  refine ⟨rfl, rfl, ?_⟩
  have hw_domain : w ∈ G.domain upper q R := polygon_subset_domain G upper q R hw
  have h_leg_zero : LateralLeg ε w w w := lateralLeg_self ε w
  have h_w_B : ε * (w - B).re ≤ 3 / 32 := by
    rw [Complex.sub_re, B_pt_re, sub_zero]
    linarith
  have h_w_w : ε * (w - w).re ≤ 3 / 32 := by
    have : (w - w).re = 0 := by simp
    rw [this, mul_zero]
    norm_num
  have h_leg0 : LateralLeg ε w v B := B_pt_leg0 G hG upper q R ε hq hR hε w w hw h_w_B
  have h_leg1 : LateralLeg ε w B w := B_pt_leg1 upper ε w w hre h_w_w
  intro k
  fin_cases k
  · dsimp
    refine ⟨fun τ hτ => B_pt_segment0 G hG upper q R ε hq hR hε w hw hτ, h_leg0⟩
  · dsimp
    refine ⟨fun τ hτ => B_pt_segment1 G hG upper q R hq hR w hw hτ, h_leg1⟩
  · dsimp
    refine ⟨fun τ _ => ?_, h_leg_zero⟩
    have : w + (τ : ℂ) * (w - w) = w := by ring
    rwa [this]

private lemma lateral_chain_start_ball (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (ε : ℝ) (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ Metric.ball (((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3, (∀ τ ∈ Icc (0 : ℝ) 1,
        p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R) ∧
        LateralLeg ε w (p k.castSucc) (p k.succ) := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  use ![v, v, v, w]
  refine ⟨rfl, rfl, ?_⟩
  have hball_sub := ball_v_subset_domain G upper q R ε hε
  have hdist : ‖w - v‖ ≤ 3 / 32 := by
    rw [Metric.mem_ball] at hw
    have hr : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
    rw [hr] at hw
    rw [← Complex.dist_eq]
    linarith
  have h_leg_short : LateralLeg ε w v w := lateralLeg_of_short hε hdist
  have h_le_32 : ε * (w - v).re ≤ 3 / 32 := by
    have h_abs : |ε * (w - v).re| ≤ ‖w - v‖ := by
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg]
        exact Complex.abs_re_le_norm _
      · rw [one_mul]
        exact Complex.abs_re_le_norm _
    exact (le_abs_self _).trans (h_abs.trans hdist)
  have h_leg_zero : LateralLeg ε w v v := lateralLeg_refl ε w v h_le_32
  have hv_mem : v ∈ G.domain upper q R := by
    apply hball_sub
    rw [Metric.mem_ball, dist_self]
    exact G.vertexRadius_positive
  intro k
  fin_cases k
  · dsimp
    refine ⟨fun τ _ => ?_, h_leg_zero⟩
    have : v + (τ : ℂ) * (v - v) = v := by ring
    rwa [this]
  · dsimp
    refine ⟨fun τ _ => ?_, h_leg_zero⟩
    have : v + (τ : ℂ) * (v - v) = v := by ring
    rwa [this]
  · dsimp
    refine ⟨fun τ hτ => ?_, h_leg_short⟩
    exact hball_sub (segment_in_ball_center G.vertexRadius_positive hw hτ)

private lemma norm_neg_v_sub_p_star (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (R ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    ‖(-((ε * (G.factor * R) : ℝ) : ℂ)) - (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ))‖ = 1 / 32 := by
  have h_fact : G.factor = 9 := hG.1
  have h_sub : (-((ε * (G.factor * R) : ℝ) : ℂ)) - (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)) =
      (((-ε * (1 / 32) : ℝ) : ℂ)) := by
    rw [h_fact]; push_cast; ring
  rw [h_sub, Complex.norm_real]
  rcases hε with rfl | rfl <;> norm_num

private lemma p_star_in_ball (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (R ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)) ∈
      Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius := by
  have hr : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
  rw [Metric.mem_ball, hr, dist_comm, Complex.dist_eq, norm_neg_v_sub_p_star G hG R ε hε]
  norm_num

private lemma p_star_in_polygon (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) :
    (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
  rw [additivePolygon, Set.mem_ofPred_eq, h_fact, h_slope, h_tilt, h_obst]
  have h_thr : 1 < G.threshold := G.threshold_large
  have hq_pos : 0 < q := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_gt_4 : 4 < R := by linarith
  have h_p_re : (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)).re = -ε * (9 * R - 1 / 32) := by
    simp only [Complex.ofReal_re]
  have h_p_im : (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)).im = 0 := by
    simp only [Complex.ofReal_im]
  have h_abs_ε : ∀ x, |ε * x| = |x| := by
    intro x
    rcases hε with rfl | rfl
    · rw [neg_one_mul, abs_neg]
    · rw [one_mul]
  have h_abs_re : |-ε * (9 * R - 1 / 32)| = 9 * R - 1 / 32 := by
    have : -ε * (9 * R - 1 / 32) = - (ε * (9 * R - 1 / 32)) := by ring
    rw [this, abs_neg, h_abs_ε]
    exact abs_of_pos (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_p_re]
    rcases hε with rfl | rfl
    · simp only [neg_neg, one_mul]
      linarith
    · simp only [neg_mul, one_mul]
      linarith
  · rw [h_p_re]
    rcases hε with rfl | rfl
    · simp only [neg_neg, one_mul]
      linarith
    · simp only [neg_mul, one_mul]
      linarith
  · rw [h_p_im, h_p_re, h_abs_re]
    simp only [abs_zero]
    linarith
  · rw [h_p_im, h_p_re, h_abs_re]
    cases upper <;> dsimp <;> linarith

private lemma p_star_re_sign (ε : ℝ) (R : ℝ) (hε : ε = -1 ∨ ε = 1) (hR : 4 < R) :
    ε * (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)).re ≤ 0 := by
  have : (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)).re = -ε * (9 * R - 1 / 32) := by simp only [Complex.ofReal_re]
  rw [this]
  rcases hε with rfl | rfl
  · simp only [neg_neg, one_mul]
    linarith
  · simp only [neg_mul, one_mul]
    linarith

private lemma lateral_chain_far_ball (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3, (∀ τ ∈ Icc (0 : ℝ) 1,
        p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R) ∧
        LateralLeg ε w (p k.castSucc) (p k.succ) := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  let neg_v : ℂ := -v
  let p_star : ℂ := (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ))
  let B : ℂ := B_pt upper p_star
  use ![v, B, p_star, w]
  refine ⟨rfl, rfl, ?_⟩
  have h_thr : 1 < G.threshold := G.threshold_large
  have hq_pos : 0 < q := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_gt_4 : 4 < R := by linarith
  have h_fact : G.factor = 9 := hG.1
  have hr : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
  have hp_poly : p_star ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper :=
    p_star_in_polygon G hG upper q R ε hq hR hε
  have hp_ball : p_star ∈ Metric.ball neg_v G.vertexRadius :=
    p_star_in_ball G hG R ε hε
  have hball_sub := ball_neg_v_subset_domain G upper q R ε hε
  have hw_dist : ‖w - neg_v‖ < 1 / 16 := by
    have h := hw
    rw [Metric.mem_ball, hr, Complex.dist_eq] at h
    exact h
  have hp_dist : ‖neg_v - p_star‖ = 1 / 32 :=
    norm_neg_v_sub_p_star G hG R ε hε
  have hdist_w_p : ‖w - p_star‖ < 3 / 32 := by
    calc ‖w - p_star‖
      _ = ‖(w - neg_v) + (neg_v - p_star)‖ := by ring_nf
      _ ≤ ‖w - neg_v‖ + ‖neg_v - p_star‖ := norm_add_le _ _
      _ < 1 / 16 + 1 / 32 := add_lt_add_of_lt_of_le hw_dist (le_of_eq hp_dist)
      _ = 3 / 32 := by norm_num
  have h_w_B : ε * (w - B).re ≤ 3 / 32 := by
    rw [Complex.sub_re, B_pt_re, sub_zero]
    have h_split : w.re = (w - neg_v).re + neg_v.re := by rw [Complex.sub_re]; ring
    rw [h_split]
    have h_neg_v_re : neg_v.re = -ε * (9 * R) := by
      simp only [neg_v, v, Complex.neg_re, Complex.ofReal_re, h_fact]
      ring
    have h_abs_re : |ε * (w - neg_v).re| ≤ ‖w - neg_v‖ := by
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg]
        exact Complex.abs_re_le_norm _
      · rw [one_mul]
        exact Complex.abs_re_le_norm _
    have h_le : ε * (w - neg_v).re ≤ 1 / 16 := by
      linarith [le_abs_self (ε * (w - neg_v).re), h_abs_re, hw_dist]
    have h_term2 : ε * neg_v.re = - (9 * R) := by
      rw [h_neg_v_re]
      rcases hε with rfl | rfl <;> ring
    calc ε * ((w - neg_v).re + neg_v.re)
      _ = ε * (w - neg_v).re + ε * neg_v.re := by ring
      _ = ε * (w - neg_v).re - 9 * R := by rw [h_term2]; ring
      _ ≤ 1 / 16 - 9 * R := by linarith [h_le]
      _ ≤ 3 / 32 := by linarith [G.threshold_large, hq_pos, hR]
  have hdiff : ε * (w - p_star).re ≤ 3 / 32 := by
    have h_abs : |ε * (w - p_star).re| ≤ ‖w - p_star‖ := by
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg]
        exact Complex.abs_re_le_norm _
      · rw [one_mul]
        exact Complex.abs_re_le_norm _
    exact (le_abs_self _).trans (h_abs.trans (le_of_lt hdist_w_p))
  have hp_sign : ε * p_star.re ≤ 0 := p_star_re_sign ε R hε hR_gt_4
  have h_leg0 : LateralLeg ε w v B := B_pt_leg0 G hG upper q R ε hq hR hε w p_star hp_poly h_w_B
  have h_leg1 : LateralLeg ε w B p_star := B_pt_leg1 upper ε w p_star hp_sign hdiff
  have h_leg2 : LateralLeg ε w p_star w := lateralLeg_of_short hε (le_of_lt hdist_w_p)
  intro k
  fin_cases k
  · dsimp
    refine ⟨fun τ hτ => B_pt_segment0 G hG upper q R ε hq hR hε p_star hp_poly hτ, h_leg0⟩
  · dsimp
    refine ⟨fun τ hτ => B_pt_segment1 G hG upper q R hq hR p_star hp_poly hτ, h_leg1⟩
  · dsimp
    refine ⟨fun τ hτ => ?_, h_leg2⟩
    exact hball_sub (segment_in_ball hp_ball hw hτ)

private lemma domain_cases (G : AdditiveLateralGeometry) (upper : Bool) (q R ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ) (hw : w ∈ G.domain upper q R) :
    w ∈ Metric.ball (((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius ∨
    w ∈ Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius ∨
    w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have h_domain : G.domain upper q R =
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∪
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius ∪
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := rfl
  rw [h_domain] at hw
  rcases hw with (hw_poly | hw_ball1) | hw_ball2
  · exact Or.inr (Or.inr hw_poly)
  · rcases hε with rfl | rfl
    · have : (-(G.factor * R : ℝ) : ℂ) = v := by
        simp only [v]; push_cast; ring
      rw [this] at hw_ball1
      exact Or.inl hw_ball1
    · have : (-(G.factor * R : ℝ) : ℂ) = -v := by
        simp only [v]; push_cast; ring
      rw [this] at hw_ball1
      exact Or.inr (Or.inl hw_ball1)
  · rcases hε with rfl | rfl
    · have : ((G.factor * R : ℝ) : ℂ) = -v := by
        simp only [v]; push_cast; ring
      rw [this] at hw_ball2
      exact Or.inr (Or.inl hw_ball2)
    · have : ((G.factor * R : ℝ) : ℂ) = v := by
        simp only [v]; push_cast; ring
      rw [this] at hw_ball2
      exact Or.inl hw_ball2

/-- Every point of a standard extended polygon is reached from the vertex
`ε · factor · R` by a chain of three admissible legs inside the polygon.
Source: `06-additive.tex:206–234`. -/
theorem lateral_monotone_chain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ) (hw : w ∈ G.domain upper q R) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3, (∀ τ ∈ Icc (0 : ℝ) 1,
        p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R) ∧
        LateralLeg ε w (p k.castSucc) (p k.succ) := by
  rcases domain_cases G upper q R ε hε w hw with hw_start | hw_far | hw_poly
  · exact lateral_chain_start_ball G hG upper q R ε hε w hw_start
  · exact lateral_chain_far_ball G hG upper q R ε hq hR hε w hw_far
  · rcases le_total 0 (ε * w.re) with hre | hre
    · exact lateral_chain_polygon_near G hG upper q R ε hq hR hε w hw_poly hre
    · exact lateral_chain_polygon_far G hG upper q R ε hq hR hε w hw_poly hre

end Hilbert16.AdditiveA
