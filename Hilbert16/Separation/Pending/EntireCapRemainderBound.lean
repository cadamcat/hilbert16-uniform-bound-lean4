import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Separation.EntireCapDefs
/-!
The nonlinear remainder of the entire cap is quadratic in the difference of
the relative input perturbations, with the coefficient `2 S`,
`S = y (1 - (1 + r) e^{-r})`, uniformly in `r = x / y > 0`.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977.
-/

namespace Hilbert16.Separation

/-- The number six is below `exp 2`, since `exp 1 > 2.718…`. -/
private lemma six_lt_exp_two : (6 : ℝ) < Real.exp 2 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_gt_d9]

/-- `e^{-2}` is below `1/6`. -/
private lemma exp_neg_two_lt_one_six : Real.exp (-2) < 1 / 6 := by
  rw [Real.exp_neg]
  have h := (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 6)).2 six_lt_exp_two
  simpa using h

/-- `e^{4/31}` is below `3/2`; indeed `e^{-4/31} ≥ 1 - 4/31`. -/
private lemma exp_four_div_31_le : Real.exp (4 / 31 : ℝ) ≤ 3 / 2 := by
  have h1 : 1 - 4 / 31 ≤ Real.exp (-(4 / 31)) := Real.one_sub_le_exp_neg (4 / 31)
  have hpos : (0 : ℝ) < 1 - 4 / 31 := by norm_num
  rw [Real.exp_neg] at h1
  have h2 : ((Real.exp (4 / 31 : ℝ))⁻¹)⁻¹ ≤ (1 - 4 / 31 : ℝ)⁻¹ := inv_anti₀ hpos h1
  have h3 : ((Real.exp (4 / 31 : ℝ))⁻¹)⁻¹ = Real.exp (4 / 31 : ℝ) := inv_inv _
  rw [h3] at h2
  have h4 : (1 - 4 / 31 : ℝ)⁻¹ = 31 / 27 := by norm_num
  rw [h4] at h2
  linarith

/-- `t² e^{-t} ≤ 4 e^{-2}` for `t ≥ 0`, from `t e^{-t} ≤ e^{-1}`. -/
private lemma sq_mul_exp_neg_le (t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-t) ≤ 4 * Real.exp (-2) := by
  have h := Real.mul_exp_neg_le_exp_neg_one (t / 2)
  have hnn : 0 ≤ (t / 2) * Real.exp (-(t / 2)) := by positivity
  have hsq : ((t / 2) * Real.exp (-(t / 2))) ^ 2 ≤ (Real.exp (-1)) ^ 2 :=
    pow_le_pow_left₀ hnn h 2
  have hexpsq : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hid : ((t / 2) * Real.exp (-(t / 2))) ^ 2 = (t ^ 2 / 4) * Real.exp (-t) := by
    rw [mul_pow, pow_two, pow_two, hexpsq]
    ring
  have hid2 : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hid, hid2] at hsq
  nlinarith [hsq]

/-- `r² e^{-(29/31) r} ≤ 3 (1 - (1 + r) e^{-r})` for `r ≥ 0`, split at `r = 2`. -/
private lemma sq_mul_exp_neg_ratio_le (r : ℝ) (hr : 0 ≤ r) :
    r ^ 2 * Real.exp (-(29 / 31 * r)) ≤ 3 * (1 - (1 + r) * Real.exp (-r)) := by
  rcases le_total r 2 with hle | hge
  · have hquad : 1 + r + r ^ 2 / 2 ≤ Real.exp r := Real.quadratic_le_exp_of_nonneg hr
    have hS : r ^ 2 / 2 * Real.exp (-r) ≤ 1 - (1 + r) * Real.exp (-r) := by
      have h := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-r)).le
      have h2 : Real.exp r * Real.exp (-r) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [h, h2]
    have hexp_le : Real.exp (2 * r / 31) ≤ 3 / 2 := by
      have h1 : 2 * r / 31 ≤ 4 / 31 := by linarith
      have h2 : Real.exp (2 * r / 31) ≤ Real.exp (4 / 31) := Real.exp_le_exp.mpr h1
      linarith [h2, exp_four_div_31_le]
    have hrw : (r ^ 2 * Real.exp (-r)) * Real.exp (2 * r / 31)
        = r ^ 2 * Real.exp (-(29 / 31 * r)) := by
      rw [mul_assoc, ← Real.exp_add, show -r + 2 * r / 31 = -(29 / 31 * r) by ring]
    rw [← hrw]
    have h3 : (r ^ 2 * Real.exp (-r)) * Real.exp (2 * r / 31)
        ≤ (r ^ 2 * Real.exp (-r)) * (3 / 2) := by
      gcongr
    have h4 : 3 * (r ^ 2 / 2 * Real.exp (-r)) = (r ^ 2 * Real.exp (-r)) * (3 / 2) := by ring
    linarith [h3, hS, h4]
  · have hr2 : 2 ≤ r := hge
    have hA : (1 + r) * Real.exp (-r) ≤ 3 * Real.exp (-2) := by
      have hexp : r - 2 + 1 ≤ Real.exp (r - 2) := Real.add_one_le_exp (r - 2)
      have hlin : 1 + r ≤ 3 * (r - 2 + 1) := by linarith
      have h3 : (1 + r) ≤ 3 * Real.exp (r - 2) := by nlinarith [hexp, hlin]
      have h4 : (1 + r) * Real.exp (-r) ≤ (3 * Real.exp (r - 2)) * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-r)).le
      have h5 : (3 * Real.exp (r - 2)) * Real.exp (-r) = 3 * Real.exp (-2) := by
        rw [mul_assoc, ← Real.exp_add, show r - 2 + -r = -2 by ring]
      linarith
    have hhalf : 3 * (1 / 2) ≤ 3 * (1 - (1 + r) * Real.exp (-r)) := by
      nlinarith [hA, exp_neg_two_lt_one_six]
    have hsmall : r ^ 2 * Real.exp (-(29 / 31 * r)) < 1 := by
      have ht : 0 ≤ 29 / 31 * r := by positivity
      have h := sq_mul_exp_neg_le (29 / 31 * r) ht
      have heq : (31 / 29 : ℝ) ^ 2 * (((29 / 31) * r) ^ 2 * Real.exp (-((29 / 31) * r)))
          = r ^ 2 * Real.exp (-(29 / 31 * r)) := by ring
      rw [← heq]
      have h2 : (31 / 29 : ℝ) ^ 2 * (((29 / 31) * r) ^ 2 * Real.exp (-((29 / 31) * r)))
          ≤ (31 / 29 : ℝ) ^ 2 * (4 * Real.exp (-2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h4 : (31 / 29 : ℝ) ^ 2 * (4 * Real.exp (-2)) < 1 := by
        have := exp_neg_two_lt_one_six
        nlinarith
      linarith
    linarith

/-- Derivative of `(1 + s) e^{-s} + s²/2 - 1` at `x`. -/
private lemma deriv_one_add_mul_exp_neg (x : ℝ) :
    deriv (fun s : ℝ => (1 + s) * Real.exp (-s) + s ^ 2 / 2 - 1) x
      = x * (1 - Real.exp (-x)) := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    convert this using 1
    · ext s; simp
    · ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
    have := (hasDerivAt_id x).pow 2
    simpa [Nat.cast_ofNat] using this.div_const 2
  have h4 : HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s) + s ^ 2 / 2 - 1)
      (1 * Real.exp (-x) + (1 + x) * (-Real.exp (-x)) + x - 0) x := by
    simpa using ((h2.mul h1).add h3).sub_const 1
  rw [h4.deriv]
  ring

/-- `1 - (1 + t) e^{-t} ≤ t²/2` for `t ≥ 0`. -/
private lemma one_sub_mul_exp_neg_le_sq (t : ℝ) (ht : 0 ≤ t) :
    1 - (1 + t) * Real.exp (-t) ≤ t ^ 2 / 2 := by
  have hmono : MonotoneOn (fun s : ℝ => (1 + s) * Real.exp (-s) + s ^ 2 / 2 - 1)
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · intro x hx
      fun_prop
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [deriv_one_add_mul_exp_neg x]
      have hexp : Real.exp (-x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      nlinarith [hx]
  have h0 : (1 + (0 : ℝ)) * Real.exp (-0) + 0 ^ 2 / 2 - 1 = 0 := by norm_num
  have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [h0] at h
  linarith

/-- `e^t - 1 - t ≤ (t²/2) e^t` for `t ≥ 0`. -/
private lemma exp_sub_one_sub_le_sq_mul (t : ℝ) (ht : 0 ≤ t) :
    Real.exp t - 1 - t ≤ t ^ 2 / 2 * Real.exp t := by
  have h := one_sub_mul_exp_neg_le_sq t ht
  have he : (0 : ℝ) < Real.exp t := Real.exp_pos t
  have h2 : (1 - (1 + t) * Real.exp (-t)) * Real.exp t ≤ (t ^ 2 / 2) * Real.exp t :=
    mul_le_mul_of_nonneg_right h he.le
  have h3 : (1 - (1 + t) * Real.exp (-t)) * Real.exp t = Real.exp t - 1 - t := by
    rw [sub_mul, one_mul, Real.exp_neg]
    field_simp
    ring
  rwa [h3] at h2

/-- `‖e^{-z} - 1 + z‖ ≤ (‖z‖²/2) e^{‖z‖}` for every complex `z`. -/
private lemma norm_exp_neg_sub_one_add_le (z : ℂ) :
    ‖Complex.exp (-z) - 1 + z‖ ≤ ‖z‖ ^ 2 / 2 * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-z) 2
  have hsum : (∑ m ∈ Finset.range 2, (-z) ^ m / (m.factorial : ℂ)) = 1 + (-z) := by
    simp [Finset.sum_range_succ]
  have hsum2 : (∑ m ∈ Finset.range 2, ‖-z‖ ^ m / (m.factorial : ℝ)) = 1 + ‖-z‖ := by
    simp [Finset.sum_range_succ]
  rw [hsum, hsum2, norm_neg] at h
  have hL : ‖Complex.exp (-z) - 1 + z‖ = ‖Complex.exp (-z) - (1 + -z)‖ := by
    congr 1
    ring
  rw [hL]
  have hstep := exp_sub_one_sub_le_sq_mul ‖z‖ (norm_nonneg z)
  linarith [h, hstep]

/- Proof sketch (constants as in the statement; helper sub-lemmas may be added here).
Put `δ = (a - b) / (1 + b)`, `w = -(r δ)`.
(1) `31/32 ≤ ‖1 + b‖ ≤ 33/32`, so `‖δ‖ ≤ (32/31) ‖a - b‖` and `‖a - b‖ ≤ 1/16`, hence
    `‖w‖ ≤ 2 r / 31`.
(2) `‖exp w - 1 - w‖ ≤ ‖w‖^2 / 2 * exp ‖w‖` for every complex `w`:
    `Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 2` (expand with `Finset.sum_range_succ`)
    gives `≤ exp t - 1 - t`, `t = ‖w‖`, and `exp t - 1 - t ≤ t^2/2 * exp t` for `t ≥ 0`
    (the difference vanishes at 0 and has derivative `t e^t + t^2/2 e^t - e^t + 1 ≥ 0`,
    or compare power series). The factor `1/2` is needed: without it (3)-(5) fail.
(3) Hence LHS ≤ `y (33/32) e^{-r} (1/2) (32/31)^2 r^2 ‖a - b‖^2 e^{2r/31}`
    `= c y r^2 e^{-29 r/31} ‖a - b‖^2` with `c = 528/961 < 0.55`.
(4) Real lemma: `0 ≤ r → r^2 * exp (-(29/31 * r)) ≤ 3 * (1 - (1 + r) * exp (-r))`.
    For `r ≤ 2`: `1 - (1 + r) e^{-r} ≥ r^2 e^{-r} / 2` (equivalently
    `e^r - 1 - r - r^2/2 ≥ 0`), and `e^{2r/31} ≤ e^{4/31} ≤ 3/2`.
    For `r ≥ 2`: `(1 + r) e^{-r}` is decreasing, so `1 - (1 + r) e^{-r} ≥ 1 - 3 e^{-2} > 1/2`,
    while `r^2 e^{-(29/31) r} ≤ (62/29)^2 e^{-2} < 1` (maximum at `r = 62/29`).
(5) `3 c ≤ 2` closes. -/
/-- The entire cap's nonlinear remainder is at most `2 S ‖a - b‖^2` for relative
input perturbations of size at most `1/32`.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977. -/
theorem norm_entireCap_remainder_le {x y : ℝ} {a b : ℂ} (hx : 0 < x) (hy : 0 < y)
    (ha : ‖a‖ ≤ 1 / 32) (hb : ‖b‖ ≤ 1 / 32) :
    let r : ℝ := x / y
    ‖(y : ℂ) * (1 + b) * ((Real.exp (-r) : ℝ) : ℂ) *
        (Complex.exp (-((r : ℂ) * ((a - b) / (1 + b)))) - 1 +
          (r : ℂ) * ((a - b) / (1 + b)))‖ ≤
      2 * (y * (1 - (1 + r) * Real.exp (-r))) * ‖a - b‖ ^ 2 := by
  dsimp only
  set r : ℝ := x / y with hr
  have hr0 : 0 ≤ r := by rw [hr]; exact (div_pos hx hy).le
  set d : ℂ := (a - b) / (1 + b) with hd
  have h1b_ub : ‖1 + b‖ ≤ 33 / 32 := by
    have h := norm_add_le (1 : ℂ) b
    simp only [norm_one] at h
    linarith
  have h1b_lb : 31 / 32 ≤ ‖1 + b‖ := by
    have h := norm_sub_le (1 + b) b
    rw [show (1 + b) - b = (1 : ℂ) by ring, norm_one] at h
    linarith
  have hd_bound : ‖d‖ ≤ 32 / 31 * ‖a - b‖ := by
    rw [hd, norm_div]
    have h := div_le_div_of_nonneg_left (norm_nonneg (a - b))
      (by norm_num : (0 : ℝ) < 31 / 32) h1b_lb
    have h2 : ‖a - b‖ / (31 / 32 : ℝ) = 32 / 31 * ‖a - b‖ := by ring
    linarith
  have hdiff : ‖a - b‖ ≤ 1 / 16 := by
    have := norm_sub_le a b
    linarith
  have hw : ‖(r : ℂ) * d‖ ≤ r * (32 / 31) * ‖a - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖d‖ ≤ r * (32 / 31 * ‖a - b‖) := mul_le_mul_of_nonneg_left hd_bound hr0
      _ = r * (32 / 31) * ‖a - b‖ := by ring
  have hExp := norm_exp_neg_sub_one_add_le ((r : ℂ) * d)
  have hstep1 :
      ‖(y : ℂ) * (1 + b) * ((Real.exp (-r) : ℝ) : ℂ) *
        (Complex.exp (-((r : ℂ) * d)) - 1 + (r : ℂ) * d)‖
      ≤ y * ‖1 + b‖ * Real.exp (-r) * (‖(r : ℂ) * d‖ ^ 2 / 2 * Real.exp ‖(r : ℂ) * d‖) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (Real.exp_pos (-r)).le]
    exact mul_le_mul_of_nonneg_left hExp (by positivity)
  have hw2 : ‖(r : ℂ) * d‖ ^ 2 ≤ (r * (32 / 31) * ‖a - b‖) ^ 2 := by
    have hnn := norm_nonneg ((r : ℂ) * d)
    nlinarith [hw, hnn]
  have hexp2 : Real.exp ‖(r : ℂ) * d‖ ≤ Real.exp (2 * r / 31) := by
    apply Real.exp_le_exp.mpr
    have h16 : r * (32 / 31) * ‖a - b‖ ≤ r * (32 / 31) * (1 / 16) := by
      have h32 : 0 ≤ r * (32 / 31) := by positivity
      exact mul_le_mul_of_nonneg_left hdiff h32
    nlinarith [hw, h16]
  have hstep2 :
      y * ‖1 + b‖ * Real.exp (-r) * (‖(r : ℂ) * d‖ ^ 2 / 2 * Real.exp ‖(r : ℂ) * d‖)
      ≤ y * (33 / 32) * Real.exp (-r) *
          ((r * (32 / 31) * ‖a - b‖) ^ 2 / 2 * Real.exp (2 * r / 31)) := by
    gcongr
  have hfinal :
      y * (33 / 32) * Real.exp (-r) *
          ((r * (32 / 31) * ‖a - b‖) ^ 2 / 2 * Real.exp (2 * r / 31))
      = (528 / 961) * (y * (r ^ 2 * Real.exp (-(29 / 31 * r)))) * ‖a - b‖ ^ 2 := by
    have hexp : Real.exp (-r) * Real.exp (2 * r / 31) = Real.exp (-(29 / 31 * r)) := by
      rw [← Real.exp_add, show -r + 2 * r / 31 = -(29 / 31 * r) by ring]
    have e1 : y * (33 / 32) * Real.exp (-r) *
          ((r * (32 / 31) * ‖a - b‖) ^ 2 / 2 * Real.exp (2 * r / 31))
        = (y * (33 / 32) * (1 / 2) * (r * (32 / 31) * ‖a - b‖) ^ 2) *
            (Real.exp (-r) * Real.exp (2 * r / 31)) := by ring
    rw [e1, hexp]
    ring
  have hstepR :
      (528 / 961) * (y * (r ^ 2 * Real.exp (-(29 / 31 * r)))) * ‖a - b‖ ^ 2
      ≤ (528 / 961) * (y * (3 * (1 - (1 + r) * Real.exp (-r)))) * ‖a - b‖ ^ 2 := by
    have h := sq_mul_exp_neg_ratio_le r hr0
    have h2 : y * (r ^ 2 * Real.exp (-(29 / 31 * r)))
        ≤ y * (3 * (1 - (1 + r) * Real.exp (-r))) :=
      mul_le_mul_of_nonneg_left h hy.le
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 528 / 961)
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hS' : 0 ≤ 1 - (1 + r) * Real.exp (-r) := by
    have h2 : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
    have h3 : (0 : ℝ) < Real.exp (-r) := Real.exp_pos (-r)
    have h4 : (1 + r) * Real.exp (-r) ≤ Real.exp r * Real.exp (-r) :=
      mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + r ≤ Real.exp r) h3.le
    have h5 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hfinal2 :
      (528 / 961) * (y * (3 * (1 - (1 + r) * Real.exp (-r)))) * ‖a - b‖ ^ 2
      ≤ 2 * (y * (1 - (1 + r) * Real.exp (-r))) * ‖a - b‖ ^ 2 := by
    have hS : 0 ≤ y * (1 - (1 + r) * Real.exp (-r)) := mul_nonneg hy.le hS'
    have hc : (528 / 961 : ℝ) * 3 ≤ 2 := by norm_num
    have h := mul_le_mul_of_nonneg_right hc (mul_nonneg hS (sq_nonneg (‖a - b‖)))
    nlinarith [h]
  calc ‖(y : ℂ) * (1 + b) * ((Real.exp (-r) : ℝ) : ℂ) *
        (Complex.exp (-((r : ℂ) * d)) - 1 + (r : ℂ) * d)‖
      ≤ y * ‖1 + b‖ * Real.exp (-r) * (‖(r : ℂ) * d‖ ^ 2 / 2 * Real.exp ‖(r : ℂ) * d‖) :=
        hstep1
    _ ≤ y * (33 / 32) * Real.exp (-r) *
          ((r * (32 / 31) * ‖a - b‖) ^ 2 / 2 * Real.exp (2 * r / 31)) := hstep2
    _ = (528 / 961) * (y * (r ^ 2 * Real.exp (-(29 / 31 * r)))) * ‖a - b‖ ^ 2 := hfinal
    _ ≤ (528 / 961) * (y * (3 * (1 - (1 + r) * Real.exp (-r)))) * ‖a - b‖ ^ 2 := hstepR
    _ ≤ 2 * (y * (1 - (1 + r) * Real.exp (-r))) * ‖a - b‖ ^ 2 := hfinal2

end Hilbert16.Separation
