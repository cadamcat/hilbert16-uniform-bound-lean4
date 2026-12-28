import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # The standard lateral geometry with a given threshold -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Take factor 9, slope 3, tilt 1/16, obstacle 1/128, vertex
radius 1/16, padding 1/128 and the logarithm
`fun upper _ _ w => if upper then Complex.log (-Complex.I * w) + Complex.I * (π / 2)
  else Complex.log (Complex.I * w) - Complex.I * (π / 2)`.
On the upper extended polygon `-I * w` lies in `Complex.slitPlane` (a point with
real part 0 has imaginary part `> q / 128 > 0`; the vertex balls have real part
near `±9 R ≠ 0`); the lower case is the reflection. Analyticity, `exp ∘ log = id`
and the derivative `1 / w` follow from `Complex.log` on the slit plane. For
`w ∈ [q, R]`: `arg (-I * w) = -π / 2`, and the ball of radius `w / 128` lies in
the polygon because `w (t (1 - p) - p) = 111 w / 2048 ≥ q / 128`, `w (1 + p) < 9 R`
and `w / 128 < 3 (9 R - 129 R / 128)`. At `-9 R`: `arg (9 R * I) = π / 2`. -/

private lemma neg_I_mul_re (w : ℂ) : (-Complex.I * w).re = w.im := by
  simp [Complex.mul_re]

private lemma neg_I_mul_im (w : ℂ) : (-Complex.I * w).im = -w.re := by
  simp [Complex.mul_im]

private lemma I_mul_re (w : ℂ) : (Complex.I * w).re = -w.im := by
  simp [Complex.mul_re]

private lemma I_mul_im (w : ℂ) : (Complex.I * w).im = w.re := by
  simp [Complex.mul_im]

private lemma dist_re_le (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  have h : z.re - w.re = (z - w).re := (Complex.sub_re z w).symm
  rw [h, Complex.dist_eq]
  exact Complex.abs_re_le_norm (z - w)

private lemma dist_im_le (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  have h : z.im - w.im = (z - w).im := (Complex.sub_im z w).symm
  rw [h, Complex.dist_eq]
  exact Complex.abs_im_le_norm (z - w)

private lemma mem_slitPlane_of_extendedPolygon (upper : Bool) (q R : ℝ)
    (hq : 1 < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ additiveExtendedPolygon 9 3 (1 / 128) (1 / 16) (1 / 16) q R upper) :
    (if upper then -Complex.I * w else Complex.I * w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hR4 : 4 < R := by linarith
  rcases hw with (hw_poly_ball1 | hw_ball2)
  · rcases hw_poly_ball1 with (hw_poly | hw_ball1)
    · dsimp [additivePolygon] at hw_poly
      rcases hw_poly with ⟨hre_gt, hre_lt, him_lt, hobs⟩
      by_cases hre0 : w.re = 0
      · left
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [I_mul_re]
          simp only [Bool.false_eq_true, ↓reduceIte, hre0, abs_zero, mul_zero, sub_zero] at hobs
          linarith
        · simp only [↓reduceIte]
          rw [neg_I_mul_re]
          simp only [↓reduceIte, hre0, abs_zero, mul_zero, sub_zero] at hobs
          linarith
      · right
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [I_mul_im]
          exact hre0
        · simp only [↓reduceIte]
          rw [neg_I_mul_im]
          simpa using hre0
    · right
      have hd : dist w (-(9 * R : ℝ) : ℂ) < 1 / 16 := hw_ball1
      have hdist := dist_re_le w (-(9 * R : ℝ) : ℂ)
      have hre_val : (-(9 * R : ℝ) : ℂ).re = -9 * R := by simp
      rw [hre_val] at hdist
      have hre_lt : w.re < 0 := by
        have : |w.re - (-9 * R)| < 1 / 16 := lt_of_le_of_lt hdist hd
        rw [abs_lt] at this
        linarith
      cases upper
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [I_mul_im]
        linarith
      · simp only [↓reduceIte]
        rw [neg_I_mul_im]
        simp
        linarith
  · right
    have hd : dist w ((9 * R : ℝ) : ℂ) < 1 / 16 := hw_ball2
    have hdist := dist_re_le w ((9 * R : ℝ) : ℂ)
    have hre_val : ((9 * R : ℝ) : ℂ).re = 9 * R := by simp
    rw [hre_val] at hdist
    have hre_gt : 0 < w.re := by
      have : |w.re - 9 * R| < 1 / 16 := lt_of_le_of_lt hdist hd
      rw [abs_lt] at this
      linarith
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [I_mul_im]
      linarith
    · simp only [↓reduceIte]
      rw [neg_I_mul_im]
      simp
      linarith

private def standardLog (upper : Bool) (w : ℂ) : ℂ :=
  bif upper then Complex.log (-Complex.I * w) + Complex.I * (Real.pi / 2 : ℝ)
  else Complex.log (Complex.I * w) - Complex.I * (Real.pi / 2 : ℝ)

private lemma standardLog_false (w : ℂ) :
    standardLog false w = Complex.log (Complex.I * w) - Complex.I * (Real.pi / 2 : ℝ) := rfl

private lemma standardLog_true (w : ℂ) :
    standardLog true w = Complex.log (-Complex.I * w) + Complex.I * (Real.pi / 2 : ℝ) := rfl

private lemma exp_standardLog (upper : Bool) (q R : ℝ) (hq : 1 < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ additiveExtendedPolygon 9 3 (1 / 128) (1 / 16) (1 / 16) q R upper) :
    Complex.exp (standardLog upper w) = w := by
  have hslit := mem_slitPlane_of_extendedPolygon upper q R hq hR hw
  cases upper
  · rw [standardLog_false]
    rw [Complex.exp_sub]
    have hne : Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    rw [Complex.exp_log hne]
    have hpi : Complex.I * (Real.pi / 2 : ℝ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]
    exact mul_div_cancel_left₀ w Complex.I_ne_zero
  · rw [standardLog_true]
    rw [Complex.exp_add]
    have hne : -Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    rw [Complex.exp_log hne]
    have hpi : Complex.I * (Real.pi / 2 : ℝ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]
    calc (-Complex.I * w) * Complex.I
      _ = - (Complex.I * Complex.I) * w := by ring
      _ = - (-1) * w := by rw [Complex.I_mul_I]
      _ = w := by ring

private lemma deriv_standardLog (upper : Bool) (q R : ℝ) (hq : 1 < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ additiveExtendedPolygon 9 3 (1 / 128) (1 / 16) (1 / 16) q R upper) :
    HasDerivAt (standardLog upper) w⁻¹ w := by
  have hslit := mem_slitPlane_of_extendedPolygon upper q R hq hR hw
  cases upper
  · have hne : Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    have h1 : HasDerivAt (fun z => Complex.I * z) Complex.I w := hasDerivAt_const_mul Complex.I
    have h2 := HasDerivAt.clog h1 hslit
    have h3 := h2.sub (hasDerivAt_const w (Complex.I * (Real.pi / 2 : ℝ)))
    rw [sub_zero] at h3
    have heq : Complex.I / (Complex.I * w) = w⁻¹ := by
      calc Complex.I / (Complex.I * w)
        _ = (Complex.I * 1) / (Complex.I * w) := by ring
        _ = 1 / w := by rw [mul_div_mul_left 1 w Complex.I_ne_zero]
        _ = w⁻¹ := one_div w
    rw [heq] at h3
    exact h3
  · have hne : -Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hI_ne : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have h1 : HasDerivAt (fun z => -Complex.I * z) (-Complex.I) w := hasDerivAt_const_mul (-Complex.I)
    have h2 := HasDerivAt.clog h1 hslit
    have h3 := h2.add (hasDerivAt_const w (Complex.I * (Real.pi / 2 : ℝ)))
    rw [add_zero] at h3
    have heq : (-Complex.I) / (-Complex.I * w) = w⁻¹ := by
      calc (-Complex.I) / (-Complex.I * w)
        _ = (-Complex.I * 1) / (-Complex.I * w) := by ring
        _ = 1 / w := by rw [mul_div_mul_left 1 w hI_ne]
        _ = w⁻¹ := one_div w
    rw [heq] at h3
    exact h3

private lemma analytic_standardLog (upper : Bool) (q R : ℝ) (hq : 1 < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ (standardLog upper)
      (additiveExtendedPolygon 9 3 (1 / 128) (1 / 16) (1 / 16) q R upper) := by
  intro w hw
  have hslit := mem_slitPlane_of_extendedPolygon upper q R hq hR hw
  cases upper
  · have h1 : AnalyticAt ℂ (fun z => Complex.I * z) w := analyticAt_const.mul analyticAt_id
    have h2 : AnalyticAt ℂ Complex.log (Complex.I * w) := analyticAt_clog hslit
    have hcomp : AnalyticAt ℂ (fun z => Complex.log (Complex.I * z)) w := h2.comp h1
    exact hcomp.sub (analyticAt_const (v := Complex.I * (Real.pi / 2 : ℝ)))
  · have h1 : AnalyticAt ℂ (fun z => -Complex.I * z) w := analyticAt_const.mul analyticAt_id
    have h2 : AnalyticAt ℂ Complex.log (-Complex.I * w) := analyticAt_clog hslit
    have hcomp : AnalyticAt ℂ (fun z => Complex.log (-Complex.I * z)) w := h2.comp h1
    exact hcomp.add (analyticAt_const (v := Complex.I * (Real.pi / 2 : ℝ)))

private lemma radial_standardLog (upper : Bool) (q R w : ℝ) (hq : 1 < q) (hw : w ∈ Icc q R) :
    standardLog upper (w : ℂ) = (Real.log w : ℂ) := by
  have hw_pos : 0 < w := by linarith [hw.1]
  cases upper
  · rw [standardLog_false]
    have hz_re : (Complex.I * (w : ℂ)).re = 0 := by simp
    have hz_im : (Complex.I * (w : ℂ)).im = w := by simp
    have hz_im_pos : 0 < (Complex.I * (w : ℂ)).im := by rw [hz_im]; exact hw_pos
    have harg : Complex.arg (Complex.I * (w : ℂ)) = Real.pi / 2 := by
      rw [Complex.arg_eq_pi_div_two_iff]
      exact ⟨hz_re, hz_im_pos⟩
    have hnorm : ‖Complex.I * (w : ℂ)‖ = w := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]
    rw [Complex.log, hnorm, harg]
    push_cast; ring
  · rw [standardLog_true]
    have hz_re : (-Complex.I * (w : ℂ)).re = 0 := by simp
    have hz_im : (-Complex.I * (w : ℂ)).im = -w := by simp
    have hz_im_neg : (-Complex.I * (w : ℂ)).im < 0 := by rw [hz_im]; linarith
    have harg : Complex.arg (-Complex.I * (w : ℂ)) = -(Real.pi / 2) := by
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      exact ⟨hz_re, hz_im_neg⟩
    have hnorm : ‖-Complex.I * (w : ℂ)‖ = w := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]
    rw [Complex.log, hnorm, harg]
    push_cast; ring

private lemma left_standardLog (upper : Bool) (q R : ℝ) (hq : 1 < q) (hR : 4 * q < R) :
    standardLog upper (-(9 * R : ℝ) : ℂ) =
      (Real.log (9 * R) : ℂ) + Complex.I * (if upper then Real.pi else -Real.pi) := by
  have hR_pos : 0 < 9 * R := by linarith
  cases upper
  · rw [standardLog_false]
    have hz_re : (Complex.I * (-(9 * R : ℝ) : ℂ)).re = 0 := by simp
    have hz_im : (Complex.I * (-(9 * R : ℝ) : ℂ)).im = -(9 * R) := by simp
    have hz_im_neg : (Complex.I * (-(9 * R : ℝ) : ℂ)).im < 0 := by rw [hz_im]; linarith
    have harg : Complex.arg (Complex.I * (-(9 * R : ℝ) : ℂ)) = -(Real.pi / 2) := by
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      exact ⟨hz_re, hz_im_neg⟩
    have hnorm : ‖Complex.I * (-(9 * R : ℝ) : ℂ)‖ = 9 * R := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
    rw [Complex.log, hnorm, harg]
    have : (if (false : Bool) then Real.pi else -Real.pi) = -Real.pi := rfl
    rw [this]
    push_cast; ring
  · rw [standardLog_true]
    have hz_re : (-Complex.I * (-(9 * R : ℝ) : ℂ)).re = 0 := by simp
    have hz_im : (-Complex.I * (-(9 * R : ℝ) : ℂ)).im = 9 * R := by simp
    have hz_im_pos : 0 < (-Complex.I * (-(9 * R : ℝ) : ℂ)).im := by rw [hz_im]; exact hR_pos
    have harg : Complex.arg (-Complex.I * (-(9 * R : ℝ) : ℂ)) = Real.pi / 2 := by
      rw [Complex.arg_eq_pi_div_two_iff]
      exact ⟨hz_re, hz_im_pos⟩
    have hnorm : ‖-Complex.I * (-(9 * R : ℝ) : ℂ)‖ = 9 * R := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
    rw [Complex.log, hnorm, harg]
    have : (if (true : Bool) then Real.pi else -Real.pi) = Real.pi := rfl
    rw [this]
    push_cast; ring

private lemma radial_room_standard (upper : Bool) (q R w : ℝ)
    (hq : 1 < q) (hR : 4 * q < R) (hw : w ∈ Icc q R) :
    (w : ℂ) ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper ∧
    Metric.ball (w : ℂ) (1 / 128 * |w|) ⊆ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper := by
  have hw_pos : 0 < w := by linarith [hw.1]
  have hw_abs : |w| = w := abs_of_pos hw_pos
  have hq_pos : 0 < q := by linarith
  have hR_pos : 0 < R := by linarith
  constructor
  · dsimp [additivePolygon]
    simp only [abs_zero]
    refine ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2], ?_, ?_⟩
    · rw [abs_of_pos hw_pos]
      linarith [hw.2]
    · rw [abs_of_pos hw_pos]
      cases upper <;> simp <;> linarith [hw.1]
  · intro z hz
    rw [Metric.mem_ball] at hz
    have hdist_re := dist_re_le z (w : ℂ)
    have hdist_im := dist_im_le z (w : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hdist_re hdist_im
    rw [hw_abs] at hz
    have hre_dist : |z.re - w| < 1 / 128 * w := lt_of_le_of_lt hdist_re hz
    have him_dist : |z.im| < 1 / 128 * w := lt_of_le_of_lt hdist_im hz
    rw [abs_lt] at hre_dist him_dist
    have hz_re_pos : 0 < z.re := by linarith
    have hz_re_abs : |z.re| = z.re := abs_of_pos hz_re_pos
    dsimp [additivePolygon]
    refine ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2], ?_, ?_⟩
    · rw [hz_re_abs]
      have : |z.im| < 1 / 128 * w := by linarith
      linarith [hw.2]
    · rw [hz_re_abs]
      split_ifs <;> linarith [hw.1]

/-- The two standard lateral polygons carry fixed holomorphic logarithms with
the real logarithm on the radial interval and the lifted values at the left
vertex. Source: `06-additive.tex:193–228`. -/
theorem exists_standard_lateral_geometry (θ : ℝ) (hθ : 1 < θ) :
    ∃ G : AdditiveLateralGeometry, G.threshold = θ ∧ StandardGeometry G := by
  let G : AdditiveLateralGeometry := {
    threshold := θ
    threshold_large := hθ
    factor := 9
    factor_large := by norm_num
    slope := 3
    slope_large := by norm_num
    tilt := 1 / 16
    tilt_positive := by norm_num
    tilt_small := by norm_num
    obstacle := 1 / 128
    obstacle_positive := by norm_num
    obstacle_small := by norm_num
    vertexRadius := 1 / 16
    vertexRadius_positive := by norm_num
    vertexRadius_small := by norm_num
    padding := 1 / 128
    padding_positive := by norm_num
    logarithm := fun upper _ _ w => standardLog upper w
    analytic := fun upper q R hq hR =>
      analytic_standardLog upper q R (lt_trans hθ hq) hR
    exponential := fun upper q R w hq hR hw =>
      exp_standardLog upper q R (lt_trans hθ hq) hR hw
    derivative := fun upper q R w hq hR hw =>
      deriv_standardLog upper q R (lt_trans hθ hq) hR hw
    radial_room := fun upper q R w hq hR hw =>
      radial_room_standard upper q R w (lt_trans hθ hq) hR hw
    radial_logarithm := fun upper q R w hq hR hw =>
      radial_standardLog upper q R w (lt_trans hθ hq) hw
    left_logarithm := fun upper q R hq hR =>
      left_standardLog upper q R (lt_trans hθ hq) hR
  }
  exact ⟨G, rfl, by dsimp [StandardGeometry]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Hilbert16.AdditiveA
