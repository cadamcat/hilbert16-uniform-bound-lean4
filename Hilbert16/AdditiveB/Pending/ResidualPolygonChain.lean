import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # Monotone two-segment chains from a vertex to every point of a standard polygon -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/- Proof sketch. This is the polygon part of the chain construction in
`Hilbert16/AdditiveA/Pending/LateralChain.lean` (cases (c) and (d) of its sketch, lemmas
`case_c_segment`, `case_c_leg`, `lateral_chain_polygon_near`, `B_pt_*`,
`lateral_chain_polygon_far`, lines 125–700; copy them, they are private there), with the
stronger leg conclusions. Standard constants: factor 9, slope 3, tilt t = 1/16,
obstacle o = 1/128; `s := if upper then 1 else -1`, vertex `v = ε 9R`.
(c) `0 ≤ ε re w`: `p = ![v, w, w]`; for `τ ∈ (0,1]`, `γ = v + τ (w - v)` lies in the polygon
(`|re γ| = 9R (1-τ) + τ |re w| < 9R`, `|im γ| = τ |im w| < 3 (9R - |re γ|)`,
`s im γ - (o q - t |re γ|) ≥ (1-τ) (9R t - o q) + τ (s im w - o q + t |re w|) > 0`); the leg moves
away from `v` (`ε re (w - v) ≤ 0` since `re v = 9Rε`), `‖w - v‖ ≤ |re (w-v)| + |im w| ≤ 4 |re (w - v)|`
(`|im w| < 3 (9R - |re w|) = 3 |re (w - v)|`); the second leg is zero.
(d) `ε re w < 0`: `p = ![v, B w, w]` with `B w := s (s im w + t |re w|) I` (on the imaginary
axis): leg 0 has slope `≤ 1` and stays in the polygon (`o q < s im (B w) < 27 R`, as in A's `B_pt_leg0`),
leg 1 has slope `t` and stays in the half-plane `s im γ + t |re γ| = s im w + t |re w|`
(`B_pt_leg1`). Both move away from `v` (`ε re` decreases from `9R` to `0` to `ε re w < 0`) and end
before `w`: `ε re (w - B w) = ε re w ≤ 0`, `ε re (w - w) = 0`. -/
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
    (hre : 0 ≤ ε * w.re) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ((ε * (G.factor * R) : ℝ) : ℂ) + (τ : ℂ) * (w - ((ε * (G.factor * R) : ℝ) : ℂ)) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  change v + (τ : ℂ) * (w - v) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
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
  have hτ0 : 0 < τ := hτ.1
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
    ε * (w - ((ε * (G.factor * R) : ℝ) : ℂ)).re ≤ 0 ∧
      ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ ≤
        4 * |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).re| ∧
      ε * (w - w).re ≤ 0 := by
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
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ((ε * (G.factor * R) : ℝ) : ℂ) + (τ : ℂ) * (B_pt upper w - ((ε * (G.factor * R) : ℝ) : ℂ)) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  change v + (τ : ℂ) * (B_pt upper w - v) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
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
  have hτ0 : 0 < τ := hτ.1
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
    (hre : ε * (w - B_pt upper w').re ≤ 0) :
    ε * (B_pt upper w' - ((ε * (G.factor * R) : ℝ) : ℂ)).re ≤ 0 ∧
      ‖B_pt upper w' - ((ε * (G.factor * R) : ℝ) : ℂ)‖ ≤
        4 * |(B_pt upper w' - ((ε * (G.factor * R) : ℝ) : ℂ)).re| ∧
      ε * (w - B_pt upper w').re ≤ 0 := by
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
    B_pt upper w + (τ : ℂ) * (w - B_pt upper w) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  have hq_pos : 0 < q := by
    have : 1 < G.threshold := G.threshold_large
    linarith
  have hR_pos : 0 < R := by linarith
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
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
    (hre' : ε * w'.re ≤ 0) (hdiff : ε * (w - w').re ≤ 0) :
    ε * (w' - B_pt upper w').re ≤ 0 ∧
      ‖w' - B_pt upper w'‖ ≤ 4 * |(w' - B_pt upper w').re| ∧
      ε * (w - w').re ≤ 0 := by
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

/-- Every point of a standard polygon is reached from the vertex `ε factor R` by two segments
lying in the polygon except at the vertex, each moving away from that vertex with slope at most
`3` (`‖d‖ ≤ 4 |re d|`) and ending no further from the vertex than the target.
Source: `06-additive.tex:193–228`. -/
theorem residual_polygon_chain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    ∃ p : Fin 3 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 2 = w ∧
      ∀ k : Fin 2, (∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
        ε * (p k.succ - p k.castSucc).re ≤ 0 ∧
        ‖p k.succ - p k.castSucc‖ ≤ 4 * |(p k.succ - p k.castSucc).re| ∧
        ε * (w - p k.succ).re ≤ 0 := by
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  by_cases hre : 0 ≤ ε * w.re
  · use ![v, w, w]
    refine ⟨rfl, rfl, ?_⟩
    intro k
    fin_cases k
    · dsimp
      refine ⟨?_, ?_⟩
      · intro τ hτ
        exact case_c_segment G hG upper q R ε hq hR hε w hw hre hτ
      · simpa [v] using case_c_leg G hG upper q R ε hε w hw hre
    · dsimp
      refine ⟨?_, ?_⟩
      · intro τ hτ
        have hseg : w + (τ : ℂ) * (w - w) = w := by ring
        rw [hseg]
        exact hw
      · simp
  · have hre_neg : ε * w.re < 0 := lt_of_not_ge hre
    let B : ℂ := B_pt upper w
    have h_w_B : ε * (w - B_pt upper w).re ≤ 0 := by
      rw [Complex.sub_re, B_pt_re, sub_zero]
      exact le_of_lt hre_neg
    use ![v, B, w]
    refine ⟨rfl, rfl, ?_⟩
    intro k
    fin_cases k
    · dsimp
      refine ⟨?_, ?_⟩
      · intro τ hτ
        exact B_pt_segment0 G hG upper q R ε hq hR hε w hw hτ
      · simpa [v, B] using B_pt_leg0 G hG upper q R ε hq hR hε w w hw h_w_B
    · dsimp
      refine ⟨?_, ?_⟩
      · intro τ hτ
        exact B_pt_segment1 G hG upper q R hq hR w hw
          ⟨le_of_lt hτ.1, hτ.2⟩
      · have hdiff : ε * (w - w).re ≤ 0 := by simp
        simpa [B] using B_pt_leg1 upper ε w w (le_of_lt hre_neg) hdiff

end Hilbert16.AdditiveB
