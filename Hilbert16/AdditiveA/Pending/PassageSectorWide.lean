import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.LogLinear
set_option maxHeartbeats 2000000

/-! # The endpoint of the inverse action stays in the lateral polygon -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/-- The endpoint value of the inverse action clears the obstacle line of the lateral polygon and
lies on the principal side of the negative ray, for any clocks in the enlarged half-plane, when the
correction is small against the aperture. Source: `06-additive.tex:129–170,193–213`. -/
theorem passage_sector {t ε κ : ℝ} (ht : 0 < t) (ht8 : t < 1 / 8) (hε0 : 0 < ε)
    (hε : ε ≤ t / 64) (hκ : κ ≤ t / 1000) (upper : Bool) {q A w δ : ℂ} (hq : 0 < q.re)
    (hqσ : -(ε * q.re) < sideIm upper q) (hA : 0 < A.re) (hAσ : -(ε * A.re) < sideIm upper A)
    (hAn : 3 / 5 * ‖q‖ ≤ ‖A‖) (hδ : ‖δ‖ < 1 / 1024) (hδim : |δ.im| < κ) (hδt : ‖δ‖ ≤ t / 1000)
    (heq : w + δ * q * Complex.log (w / q) = A) (hnear : ‖w - A‖ ≤ ‖A‖ / 64) :
    5 / 16 * t * ‖q‖ < sideIm upper w + t * |w.re| ∧
      (0 < w.re ∨ (0 < sideIm upper w ∧ -w.re ≤ sideIm upper w)) := by
  have hN : 0 < ‖A‖ := lt_of_lt_of_le hA (Complex.re_le_norm A)
  have hQ : 0 < ‖q‖ := lt_of_lt_of_le hq (Complex.re_le_norm q)
  have hq0 : q ≠ 0 := norm_pos_iff.mp hQ
  have hεsmall : ε ≤ 1 / 512 := by
    have ht64 : t / 64 < 1 / 512 := by nlinarith [ht8]
    exact le_trans hε ht64.le
  have hAnearRe : |w.re - A.re| ≤ ‖A‖ / 64 := by
    have h := Complex.abs_re_le_norm (w - A)
    rw [Complex.sub_re] at h
    exact h.trans hnear
  have hAnearSide : |sideIm upper w - sideIm upper A| ≤ ‖A‖ / 64 := by
    rw [← sideIm_sub, abs_sideIm]
    exact (Complex.abs_im_le_norm (w - A)).trans hnear
  have hNwlo : 63 / 64 * ‖A‖ ≤ ‖w‖ := by
    have h := norm_sub_norm_le A w
    rw [norm_sub_rev] at h
    linarith
  have hNwhi : ‖w‖ ≤ 65 / 64 * ‖A‖ := by
    have h := norm_sub_norm_le w A
    linarith
  have hQhi : ‖q‖ ≤ 5 / 3 * ‖A‖ := by
    nlinarith [hAn]
  have hratio : (1 / 2 : ℝ) ≤ ‖w / q‖ := by
    rw [norm_div]
    apply (le_div_iff₀ hQ).2
    have h := mul_le_mul_of_nonneg_left hAn (by norm_num : (0 : ℝ) ≤ 63 / 64)
    nlinarith [hNwlo]
  have hlogabs : |Real.log ‖w / q‖| ≤ 2 * ‖w / q‖ :=
    abs_log_le_two_mul hratio
  have hqlogabs : ‖q‖ * |Real.log ‖w / q‖| ≤ 3 * ‖A‖ := by
    rw [norm_div]
    have hmul := mul_le_mul_of_nonneg_left hlogabs hQ.le
    rw [norm_div] at hmul
    have hcancel : ‖q‖ * (2 * (‖w‖ / ‖q‖)) = 2 * ‖w‖ := by
      field_simp [ne_of_gt hQ]
    rw [hcancel] at hmul
    nlinarith [hNwhi]
  have hlog : ‖Complex.log (w / q)‖ ≤ |Real.log ‖w / q‖| + Real.pi := by
    calc
      ‖Complex.log (w / q)‖ ≤ |(Complex.log (w / q)).re| +
          |(Complex.log (w / q)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖w / q‖| + |(w / q).arg| := by
        simp [Complex.log_re, Complex.log_im]
      _ ≤ |Real.log ‖w / q‖| + Real.pi := by
        gcongr
        exact Complex.abs_arg_le_pi (w / q)
  have hqlog : ‖q‖ * ‖Complex.log (w / q)‖ ≤ 10 * ‖A‖ := by
    have h1 := mul_le_mul_of_nonneg_left hlog hQ.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h2 := mul_le_mul_of_nonneg_left hpi hQ.le
    nlinarith [hqlogabs, hQhi]
  have hdiff_eq : w - A = -(δ * q * Complex.log (w / q)) := by
    calc
      w - A = (w + δ * q * Complex.log (w / q)) - A -
          δ * q * Complex.log (w / q) := by ring
      _ = -(δ * q * Complex.log (w / q)) := by rw [heq]; ring
  have hdiff : ‖w - A‖ ≤ (t / 100) * ‖A‖ := by
    rw [hdiff_eq]
    calc
      ‖-(δ * q * Complex.log (w / q))‖ = ‖δ‖ * ‖q‖ * ‖Complex.log (w / q)‖ := by
        simp
      _ ≤ (t / 1000) * ‖q‖ * ‖Complex.log (w / q)‖ := by
        calc
          ‖δ‖ * ‖q‖ * ‖Complex.log (w / q)‖ =
              ‖δ‖ * (‖q‖ * ‖Complex.log (w / q)‖) := by ring
          _ ≤ (t / 1000) * (‖q‖ * ‖Complex.log (w / q)‖) :=
            mul_le_mul_of_nonneg_right hδt (mul_nonneg (norm_nonneg q) (norm_nonneg _))
          _ = (t / 1000) * ‖q‖ * ‖Complex.log (w / q)‖ := by ring
      _ = (t / 1000) * (‖q‖ * ‖Complex.log (w / q)‖) := by ring
      _ ≤ (t / 1000) * (10 * ‖A‖) :=
        mul_le_mul_of_nonneg_left hqlog (by positivity)
      _ = (t / 100) * ‖A‖ := by ring
  have hsmall : ‖w - A‖ ≤ ‖A‖ / 800 := by
    have h := mul_le_mul_of_nonneg_right ht8.le (norm_nonneg A)
    nlinarith [hdiff]
  have hAnearReT : |w.re - A.re| ≤ (t / 100) * ‖A‖ := by
    exact (Complex.abs_re_le_norm (w - A)).trans hdiff
  have hAnearSideT : |sideIm upper w - sideIm upper A| ≤ (t / 100) * ‖A‖ := by
    rw [← sideIm_sub, abs_sideIm]
    exact (Complex.abs_im_le_norm (w - A)).trans hdiff
  have hsideA : ‖A‖ * (7 / 8 * t) ≤ sideIm upper A + t * A.re := by
    have hnA := Complex.norm_le_abs_re_add_abs_im A
    rw [abs_of_pos hA, ← abs_sideIm upper A] at hnA
    by_cases hs : 0 ≤ sideIm upper A
    · have habs : |sideIm upper A| = sideIm upper A := abs_of_nonneg hs
      have htn := mul_le_mul_of_nonneg_left hnA ht.le
      have hts : t * sideIm upper A ≤ sideIm upper A := by
        have ht1 : t ≤ 1 := by linarith [ht8]
        nlinarith [mul_le_mul_of_nonneg_right ht1 hs]
      rw [habs] at htn
      nlinarith
    · have hsneg : sideIm upper A < 0 := lt_of_not_ge hs
      have hneg : -sideIm upper A < ε * A.re := by linarith [hAσ]
      have hnegN : -sideIm upper A ≤ ‖A‖ / 512 := by
        have hmul1 := mul_le_mul_of_nonneg_right hεsmall hA.le
        have hmul2 := mul_le_mul_of_nonneg_left (Complex.re_le_norm A)
          (by norm_num : (0 : ℝ) ≤ (1 / 512 : ℝ))
        linarith
      have hReLo : 511 / 512 * ‖A‖ ≤ A.re := by
        rw [abs_of_neg hsneg] at hnA
        nlinarith
      have hcoef : 63 / 64 * t ≤ t - ε := by nlinarith [hε]
      have hte : 0 ≤ t - ε := by nlinarith [hε]
      have hprod : 63 / 64 * t * (511 / 512 * ‖A‖) ≤ (t - ε) * A.re :=
        mul_le_mul hcoef hReLo (by positivity) hte
      have hbase : (t - ε) * A.re < sideIm upper A + t * A.re := by
        linarith [hAσ]
      nlinarith [hprod, hbase]
  have hsideW : sideIm upper A - (t / 100) * ‖A‖ ≤ sideIm upper w := by
    have h := (abs_le.mp hAnearSideT).1
    nlinarith
  have hReW : A.re - (t / 100) * ‖A‖ ≤ w.re := by
    have h := (abs_le.mp hAnearReT).1
    nlinarith
  have hAbsReW : A.re - (t / 100) * ‖A‖ ≤ |w.re| := by
    exact le_trans hReW (le_abs_self w.re)
  have hsideTarget : 5 / 16 * t * ‖q‖ < sideIm upper w + t * |w.re| := by
    have hsideLower : 7 / 8 * t * ‖A‖ - (1 + t) * ((t / 100) * ‖A‖) ≤
        sideIm upper w + t * |w.re| := by
      have hscaled := mul_le_mul_of_nonneg_left hAbsReW ht.le
      nlinarith [hsideA, hsideW]
    have herror : (1 + t) * ((t / 100) * ‖A‖) ≤ 9 / 800 * (t * ‖A‖) := by
      have h1 : 1 + t ≤ 9 / 8 := by linarith [ht8]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (t / 100) * ‖A‖)
      nlinarith
    have hL : 691 / 800 * t * ‖A‖ ≤ sideIm upper w + t * |w.re| := by
      nlinarith [hsideLower, herror, ht8, hN]
    have hQhi' : ‖q‖ ≤ 5 / 3 * ‖A‖ := hQhi
    have htarget := mul_le_mul_of_nonneg_left hQhi' (by positivity : 0 ≤ 5 / 16 * t)
    nlinarith [hL, htarget, mul_pos ht hN]
  refine ⟨hsideTarget, ?_⟩
  by_cases hcase : ‖A‖ / 64 < A.re
  · left
    have hcoord := (abs_le.mp hAnearRe).1
    have hdiffsmall : ‖A‖ / 800 ≤ ‖A‖ / 64 := by nlinarith [hN]
    nlinarith [hsmall, hN]
  · right
    have hReHi : A.re ≤ ‖A‖ / 64 := le_of_not_gt hcase
    have hεx : ε * A.re ≤ ‖A‖ / 32768 := by
      have h1 := mul_le_mul_of_nonneg_right hεsmall hA.le
      have h2 := mul_le_mul_of_nonneg_left hReHi (by norm_num : (0 : ℝ) ≤ (1 / 512 : ℝ))
      nlinarith
    have hnA := Complex.norm_le_abs_re_add_abs_im A
    rw [abs_of_pos hA, ← abs_sideIm upper A] at hnA
    have hsideAbs : 63 / 64 * ‖A‖ ≤ |sideIm upper A| := by nlinarith
    have hsidePos : 0 < sideIm upper A := by
      by_contra hnot
      have hsnonpos : sideIm upper A ≤ 0 := le_of_not_gt hnot
      have habs : |sideIm upper A| = -sideIm upper A := abs_of_nonpos hsnonpos
      rw [habs] at hsideAbs
      nlinarith [hAσ]
    have hsideAbPos : ‖A‖ / 2 ≤ sideIm upper A := by
      rw [abs_of_pos hsidePos] at hsideAbs
      linarith
    have hsideWpos : 0 < sideIm upper w := by
      have h := (abs_le.mp hAnearSide).1
      nlinarith [hsmall, hN]
    have hcoord := (abs_le.mp hAnearReT).1
    have hReWLower : -‖A‖ / 800 ≤ w.re := by nlinarith [hsmall, ht8]
    have hReWupperSide : -w.re ≤ sideIm upper w := by
      have hside := (abs_le.mp hAnearSide).1
      nlinarith [hsideAbPos, hsmall, hN]
    exact ⟨hsideWpos, hReWupperSide⟩

end Hilbert16.AdditiveA
