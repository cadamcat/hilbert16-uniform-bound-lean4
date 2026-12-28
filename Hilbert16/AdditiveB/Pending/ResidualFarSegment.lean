import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # A forward segment to the points of the far vertex ball outside the polygon -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

private lemma residualFarBasePoint_mem_polygon (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (upper : Bool) (q R ε : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (hε : ε = -1 ∨ ε = 1) :
    (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  have h_fact : G.factor = 9 := hG.1
  have h_slope : G.slope = 3 := hG.2.1
  have h_tilt : G.tilt = 1 / 16 := hG.2.2.1
  have h_obst : G.obstacle = 1 / 128 := hG.2.2.2.1
  rw [additivePolygon, Set.mem_ofPred_eq, h_fact, h_slope, h_tilt, h_obst]
  have hq_pos : 0 < q := by linarith [G.threshold_large]
  have hq_gt_one : 1 < q := by linarith [G.threshold_large]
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
    have : -ε * (9 * R - 1 / 32) = -(ε * (9 * R - 1 / 32)) := by ring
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

private lemma residualFarBasePoint_mem_ball (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (R ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)) ∈
      Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius := by
  have h_fact : G.factor = 9 := hG.1
  have h_radius : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
  have hdist : ‖(-((ε * (G.factor * R) : ℝ) : ℂ)) -
      (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ))‖ = 1 / 32 := by
    have h_sub : -((ε * (G.factor * R) : ℝ) : ℂ) -
        (((-ε * (9 * R - 1 / 32) : ℝ) : ℂ)) = (((-ε * (1 / 32) : ℝ) : ℂ)) := by
      rw [h_fact]
      push_cast
      ring
    rw [h_sub, Complex.norm_real]
    rcases hε with rfl | rfl <;> norm_num
  rw [Metric.mem_ball, h_radius, dist_comm, Complex.dist_eq, hdist]
  norm_num

private lemma residual_segment_in_ball {c p p' : ℂ} {r : ℝ}
    (hp : p ∈ Metric.ball c r) (hp' : p' ∈ Metric.ball c r)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p + (τ : ℂ) * (p' - p) ∈ Metric.ball c r := by
  have hsum : (1 - τ) + τ = (1 : ℝ) := by ring
  have hconv : p + (τ : ℂ) * (p' - p) = (1 - τ) • p + τ • p' := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hconv]
  exact (convex_ball c r) hp hp' (sub_nonneg.mpr hτ.2) hτ.1 hsum

/- Proof sketch. Standard constants (factor 9, slope 3, tilt 1/16, obstacle 1/128, vertex
radius 1/16), `1 < q`, `4 q < R`. Put `v' = -ε 9R` (far vertex) and `p = -ε (9R - 1/32)`.
(1) `p` is in the polygon: `|im p| = 0 < 3 (9R - |re p|) = 3/32`, and the obstacle line holds
because `o q - t (9R - 1/32) < 0` (as A's `p_star_in_polygon`, LateralChain.lean:763).
(2) The ball about `v'` is convex and contains `p` (`‖p - v'‖ = 1/32 < 1/16`) and `w`.
(3) Slope. Put `d := -ε re (w - p)`; the claim is `‖w - p‖ ≤ 16 d`. Since `w` is in the ball
but not in the polygon, and the obstacle line holds near `v'` (`|im w| < 1/16`), either
`9R ≤ |re w|`, and then `d ≥ 1/32` and `‖w - p‖ < 3/32`; or `x := 9R - |re w| > 0` and
`|im w| ≥ 3 x`, and then `10 x² < 1/256`, `x < 1/50`, `d = 1/32 - x > 1/90` and
`‖w - p‖² = d² + (im w)² < d² + 1/256 ≤ (16 d)²`. -/
/-- Every point of the far vertex ball outside a standard polygon is the end of a segment
inside that ball from the real polygon point at distance `1/32` from the far vertex, moving
towards the far vertex with slope at most `16`. Source: `06-additive.tex:193–228`. -/
theorem residual_far_segment (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius)
    (hwp : w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ) +
          (τ : ℂ) * (w - (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ)) ∈
          Metric.ball (-((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius) ∧
      ‖w - (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ)‖ ≤
        -(16 * (ε * (w - (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ)).re)) := by
  let p : ℂ := (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ)
  let c : ℂ := -((ε * (G.factor * R) : ℝ) : ℂ)
  have hfactor : G.factor = 9 := hG.1
  have hslope : G.slope = 3 := hG.2.1
  have htilt : G.tilt = 1 / 16 := hG.2.2.1
  have hobstacle : G.obstacle = 1 / 128 := hG.2.2.2.1
  have hradius : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
  have hq_gt_one : 1 < q := by linarith [G.threshold_large]
  have hR_gt_four : 4 < R := by linarith
  have hc_re : c.re = -ε * (9 * R) := by simp [c, hfactor]
  have hc_im : c.im = 0 := by simp [c]
  have hball : ‖w - c‖ < 1 / 16 := by
    have hh := hw
    rw [Metric.mem_ball, hradius, Complex.dist_eq] at hh
    exact hh
  have hε_abs : ∀ y : ℝ, |ε * y| = |y| := by
    intro y
    rcases hε with rfl | rfl <;> simp
  have hshift_eq : ε * (w - c).re = 9 * R + ε * w.re := by
    rw [Complex.sub_re, hc_re]
    rcases hε with rfl | rfl <;> ring
  have hshift_abs : |ε * (w - c).re| < 1 / 16 := by
    rw [hε_abs]
    exact (Complex.abs_re_le_norm (w - c)).trans_lt hball
  have hside : ε * w.re < 0 := by
    have hupper := (abs_lt.mp hshift_abs).2
    rw [hshift_eq] at hupper
    linarith
  have h_abs_re : |w.re| = -ε * w.re := by
    rcases hε with rfl | rfl
    · have : 0 < w.re := by simpa using (neg_pos.mpr hside)
      rw [abs_of_pos this]
      ring
    · have : w.re < 0 := by simpa using hside
      rw [abs_of_neg this]
      ring
  have him_eq : (w - c).im = w.im := by simp [hc_im]
  have him : |w.im| < 1 / 16 := by
    rw [← him_eq]
    exact (Complex.abs_im_le_norm (w - c)).trans_lt hball
  have hcenter_dist : ‖c - p‖ = 1 / 32 := by
    have hsub : c - p = (((-ε * (1 / 32) : ℝ) : ℂ)) := by
      simp [c, p, hfactor]
      push_cast
      ring
    rw [hsub, Complex.norm_real]
    rcases hε with rfl | rfl <;> norm_num
  have hp_poly : p ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    simpa [p, hfactor] using residualFarBasePoint_mem_polygon G hG upper q R ε hq hR hε
  have hp_ball : p ∈ Metric.ball c G.vertexRadius := by
    simpa [p, c, hfactor] using residualFarBasePoint_mem_ball G hG R ε hε
  have hxp : p ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := hp_poly
  refine ⟨hxp, ?_, ?_⟩
  · intro τ hτ
    exact residual_segment_in_ball hp_ball hw hτ
  · let x : ℝ := 9 * R - |w.re|
    let d : ℝ := 1 / 32 - x
    have hdp : (-ε) * (w - p).re = d := by
      rw [Complex.sub_re]
      simp only [p, Complex.ofReal_re]
      rw [hfactor]
      dsimp [d, x]
      rw [h_abs_re]
      rcases hε with rfl | rfl <;> norm_num <;> ring
    have hrhs : -(16 * (ε * (w - p).re)) = 16 * d := by
      calc
        -(16 * (ε * (w - p).re)) = 16 * ((-ε) * (w - p).re) := by ring
        _ = 16 * d := by rw [hdp]
    rw [hrhs]
    by_cases hx : x ≤ 0
    · have hdlarge : 1 / 32 ≤ d := by dsimp [d, x]; linarith
      have hdist : ‖w - p‖ < 3 / 32 := by
        calc
          ‖w - p‖ = ‖(w - c) + (c - p)‖ := by congr 1 <;> ring
          _ ≤ ‖w - c‖ + ‖c - p‖ := norm_add_le _ _
          _ < 1 / 16 + 1 / 32 := add_lt_add_of_lt_of_le hball (le_of_eq hcenter_dist)
          _ = 3 / 32 := by norm_num
      have hrhs_lower : 3 / 32 ≤ 16 * d := by nlinarith
      exact (le_of_lt hdist).trans hrhs_lower
    · have hxpos : 0 < x := lt_of_not_ge hx
      have hxlt : x < 1 / 16 := by
        have hshift_x : ε * (w - c).re = x := by
          rw [Complex.sub_re, hc_re]
          dsimp [x]
          rw [h_abs_re]
          rcases hε with rfl | rfl <;> ring
        have hxnorm : x ≤ ‖w - c‖ := by
          calc
            x = |ε * (w - c).re| := by rw [hshift_x, abs_of_pos hxpos]
            _ ≤ ‖w - c‖ := by rw [hε_abs]; exact Complex.abs_re_le_norm _
        linarith
      have habs_lt : |w.re| < 9 * R := by dsimp [x] at hxpos; linarith
      have hcoord : -9 * R < w.re ∧ w.re < 9 * R := by
        rcases abs_lt.mp habs_lt with ⟨hl, hu⟩
        exact ⟨by linarith, by linarith⟩
      have h_abs_formula : |w.re| = 9 * R - x := by dsimp [x]; ring
      have hleft : 1 / 128 * q - 1 / 16 * |w.re| < -1 / 16 := by
        rw [h_abs_formula]
        nlinarith [hR, hR_gt_four, hxlt]
      have hright : -1 / 16 < (if upper then w.im else -w.im) := by
        cases upper <;> dsimp <;> rcases abs_lt.mp him with ⟨hl, hu⟩ <;> linarith
      have h_obstacle_line :
          1 / 128 * q - 1 / 16 * |w.re| < (if upper then w.im else -w.im) := by
        linarith
      have h_not_slope : ¬ |w.im| < 3 * (9 * R - |w.re|) := by
        intro h_slope_line
        apply hwp
        rw [additivePolygon, Set.mem_ofPred_eq, hfactor, hslope, htilt, hobstacle]
        exact ⟨hcoord.1, hcoord.2, h_slope_line, h_obstacle_line⟩
      have hslope_fail : 3 * x ≤ |w.im| := by
        dsimp [x]
        exact le_of_not_gt h_not_slope
      have hnorm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hnorm_sq_lt : (w - c).re ^ 2 + (w - c).im ^ 2 < 1 / 256 := by
        rw [← hnorm_sq_eq (w - c)]
        nlinarith [hball, norm_nonneg (w - c)]
      have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hreal_sq : (w - c).re ^ 2 = x ^ 2 := by
        have hshift_x : ε * (w - c).re = x := by
          rw [Complex.sub_re, hc_re]
          dsimp [x]
          rw [h_abs_re]
          rcases hε with rfl | rfl <;> ring
        calc
          (w - c).re ^ 2 = (ε * (w - c).re) ^ 2 := by rw [mul_pow, hε_sq]; ring
          _ = x ^ 2 := by rw [hshift_x]
      have him_sq : (3 * x) ^ 2 ≤ (w - c).im ^ 2 := by
        have himabs_sq : |w.im| ^ 2 = (w - c).im ^ 2 := by rw [← him_eq, sq_abs]
        have him_nonneg : 0 ≤ |w.im| := abs_nonneg _
        have hx_nonneg : 0 ≤ 3 * x := by positivity
        have hprod := mul_nonneg (sub_nonneg.mpr hslope_fail)
          (add_nonneg him_nonneg hx_nonneg)
        nlinarith [himabs_sq]
      have hten : 10 * x ^ 2 < 1 / 256 := by nlinarith only [hnorm_sq_lt, hreal_sq, him_sq]
      have hx50 : x < 1 / 50 := by nlinarith only [hten, hxpos]
      have hrat : (1 : ℝ) / 90 < 1 / 32 - 1 / 50 := by norm_num
      have hd90 : 1 / 90 < d := by
        dsimp [d]
        linarith only [hx50, hrat]
      have him_p : (w - p).im = w.im := by simp [p]
      have hreal_abs : |(w - p).re| = d := by
        have hε_abs' : ∀ y : ℝ, |(-ε) * y| = |y| := by
          intro y
          rcases hε with rfl | rfl <;> simp
        calc
          |(w - p).re| = |(-ε) * (w - p).re| := (hε_abs' _).symm
          _ = |d| := congrArg abs hdp
          _ = d := abs_of_pos (by linarith [hd90])
      have hnorm_upper : ‖w - p‖ ≤ d + |w.im| := by
        calc
          ‖w - p‖ ≤ |(w - p).re| + |(w - p).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = d + |w.im| := by rw [hreal_abs, him_p]
      have hnorm_bound : ‖w - p‖ ≤ 16 * d := by
        calc
          ‖w - p‖ ≤ d + |w.im| := hnorm_upper
          _ ≤ d + 1 / 16 := by linarith [him]
          _ ≤ 16 * d := by linarith [hd90]
      exact hnorm_bound

end Hilbert16.AdditiveB
