import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
/-! # The action segment between two clocks of a clock room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

private lemma additiveA_weighted_pos {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) (ha : 0 < a) (hb : 0 < b) : 0 < u * a + v * b := by
  by_cases hzero : u = 0
  · have hv1 : v = 1 := by linarith
    simpa [hzero, hv1] using hb
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hzero)
    have h₁ : 0 < u * a := mul_pos hpos ha
    have h₂ : 0 ≤ v * b := mul_nonneg hv hb.le
    linarith

private lemma additiveA_real_cone_product_bound {ε a b x y n m : ℝ}
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (han : a ≤ n) (hbm : b ≤ m)
    (hxabs : |x| ≤ n) (hyabs : |y| ≤ m)
    (hxcone : -(ε * a) < x) (hycone : -(ε * b) < y) :
    -(ε * n * m) ≤ a * b + x * y := by
  have hxhi : x ≤ n := (abs_le.mp hxabs).2
  have hyhi : y ≤ m := (abs_le.mp hyabs).2
  have hn : 0 ≤ n := le_trans ha han
  have hm : 0 ≤ m := le_trans hb hbm
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · have hxy : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx.le hy.le
      have hab : 0 ≤ a * b := mul_nonneg ha hb
      have hnm : 0 ≤ ε * n * m := mul_nonneg (mul_nonneg hε hn) hm
      linarith
    · have hy0 : 0 ≤ y := le_of_not_gt hy
      have hxy : (-(ε * a)) * y ≤ x * y := by
        simpa [neg_mul] using mul_le_mul_of_nonneg_right hxcone.le hy0
      have hprod : a * y ≤ n * m := mul_le_mul han hyhi hy0 hn
      have hprod' : ε * (a * y) ≤ ε * (n * m) :=
        mul_le_mul_of_nonneg_left hprod hε
      have hab : 0 ≤ a * b := mul_nonneg ha hb
      nlinarith [hxy, hprod']
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    by_cases hy : y < 0
    · have hxy : (-(ε * b)) * x ≤ y * x := by
        simpa [neg_mul] using mul_le_mul_of_nonneg_right hycone.le hx0
      have hprod : b * x ≤ m * n := mul_le_mul hbm hxhi hx0 hm
      have hprod' : ε * (b * x) ≤ ε * (m * n) :=
        mul_le_mul_of_nonneg_left hprod hε
      have hab : 0 ≤ a * b := mul_nonneg ha hb
      nlinarith [hxy, hprod']
    · have hy0 : 0 ≤ y := le_of_not_gt hy
      have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
      have hab : 0 ≤ a * b := mul_nonneg ha hb
      have hnm : 0 ≤ ε * n * m := mul_nonneg (mul_nonneg hε hn) hm
      linarith

private lemma additiveA_segment_quadratic_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (3 / 5 * (a + b)) ^ 2 ≤ a ^ 2 + b ^ 2 - (1 / 4 : ℝ) * a * b := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith [sq_nonneg (a - b), hab]

private lemma additiveA_nonneg_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b)
    (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra h
  have hba : b < a := lt_of_not_ge h
  have hapos : 0 < a := lt_of_le_of_lt hb hba
  have hdiff : 0 < a - b := sub_pos.mpr hba
  have hsum : 0 < a + b := by linarith
  have hprod : 0 < (a - b) * (a + b) := mul_pos hdiff hsum
  nlinarith

private lemma additiveA_segment_product_lower {ε u τ n m A : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hn : 0 ≤ n)
    (hrev : τ * m ≤ A + u * n) :
    -(ε * (A * n)) ≤ u * n ^ 2 - ε * τ * n * m := by
  have hmul := mul_le_mul_of_nonneg_left hrev (mul_nonneg hε hn)
  have hrest : 0 ≤ (1 - ε) * (u * n ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hε1) (mul_nonneg hu (sq_nonneg n))
  nlinarith

/- Proof sketch. Let `σ = if upper then 1 else -1`, `u = (1 - τ) q`, `v = τ Q`, `A = u + v`.
From the room: `re q > θ ≥ 1 > 0`; `‖Q‖ > 4 ‖q‖ > 4` so `log ‖Q‖ > 0` and
`re Q > re q + s log ‖Q‖ > 0`. Cone bounds: `σ im q > -ε re q`, `σ im Q > -ε re Q`, so
`re (q Q̄) = re q re Q + (σ im q)(σ im Q) ≥ -ε ‖q‖ ‖Q‖` (case split on signs), and
`‖A‖² = ‖u‖² + ‖v‖² + 2 re (u v̄) ≥ ‖u‖² + ‖v‖² - (1/4) ‖u‖ ‖v‖ ≥ (9/25) (‖u‖ + ‖v‖)²`.
`re A`, `σ im A + ε re A` and `A q̄ = (1 - τ) ‖q‖² + τ Q q̄` are convex combinations of the
corresponding positive quantities at `q` and `Q` (`(q q̄) = ‖q‖²` real positive). The last
bound is the cone estimate for the pair `(A, q)`, both in the cone. -/
set_option maxHeartbeats 800000 in
/-- Points of the segment between the clocks of a clock room keep a fixed
fraction of the convex combination of the clock moduli, stay in the enlarged
half-plane of the determination, and keep their angle to the inner clock
there. Source: `06-additive.tex:129–170`. -/
theorem clockRoom_segment {θ s ε : ℝ} (hθ : 1 ≤ θ) (hs : 0 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ 1 / 8)
    {upper : Bool} {q Q : ℂ} (h : (q, Q) ∈ additiveWideClockRoom θ s ε upper) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    3 / 5 * ((1 - τ) * ‖q‖ + τ * ‖Q‖) ≤ ‖q + (τ : ℂ) * (Q - q)‖ ∧
      0 < (q + (τ : ℂ) * (Q - q)).re ∧
      -(ε * (q + (τ : ℂ) * (Q - q)).re) <
        (if upper then (q + (τ : ℂ) * (Q - q)).im else -(q + (τ : ℂ) * (Q - q)).im) ∧
      -(ε * (‖q + (τ : ℂ) * (Q - q)‖ * ‖q‖)) ≤ ((q + (τ : ℂ) * (Q - q)) * starRingEnd ℂ q).re := by
  have hτ0 : 0 ≤ τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  have hu0 : 0 ≤ 1 - τ := by linarith
  have huv : (1 - τ) + τ = 1 := by ring
  change θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧ s * Real.log ‖Q‖ < (Q - q).re ∧
    -(ε * q.re) < (if upper then q.im else -q.im) ∧
    -(ε * Q.re) < (if upper then Q.im else -Q.im) at h
  rcases h with ⟨hqθ, hqQ, hlog, hqcone, hQcone⟩
  have hqre : 0 < q.re := by linarith
  have hqnorm : 1 < ‖q‖ := by
    have hqle : q.re ≤ ‖q‖ := Complex.re_le_norm q
    linarith
  have hQnorm : 1 < ‖Q‖ := by
    have hn : 0 ≤ ‖q‖ := norm_nonneg q
    nlinarith
  have hlogpos : 0 < Real.log ‖Q‖ := Real.log_pos hQnorm
  have hslog : 0 ≤ s * Real.log ‖Q‖ := mul_nonneg hs hlogpos.le
  have hQre : 0 < Q.re := by
    rw [Complex.sub_re] at hlog
    linarith
  have hqcone' : -(ε * q.re) < (if upper then q.im else -q.im) := hqcone
  have hQcone' : -(ε * Q.re) < (if upper then Q.im else -Q.im) := hQcone
  let xq : ℝ := if upper then q.im else -q.im
  let xQ : ℝ := if upper then Q.im else -Q.im
  have hxq : |xq| ≤ ‖q‖ := by
    dsimp [xq]
    split <;> simpa [abs_neg] using Complex.abs_im_le_norm q
  have hxQ : |xQ| ≤ ‖Q‖ := by
    dsimp [xQ]
    split <;> simpa [abs_neg] using Complex.abs_im_le_norm Q
  have hcross : -(ε * ‖q‖ * ‖Q‖) ≤ (Q * starRingEnd ℂ q).re := by
    have hdot := additiveA_real_cone_product_bound (ε := ε) (a := q.re) (b := Q.re)
      (x := xq) (y := xQ) (n := ‖q‖) (m := ‖Q‖) hε0.le hqre.le hQre.le
      (Complex.re_le_norm q) (Complex.re_le_norm Q) hxq hxQ
      (by simpa [xq] using hqcone') (by simpa [xQ] using hQcone')
    have hformula : (Q * starRingEnd ℂ q).re = q.re * Q.re + xq * xQ := by
      cases upper <;> simp [xq, xQ, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.star_def, mul_comm, mul_left_comm, mul_assoc]
    rw [hformula]
    nlinarith [hdot]

  let A : ℂ := q + (τ : ℂ) * (Q - q)
  have hAeq : A = ((1 - τ : ℝ) : ℂ) * q + (τ : ℂ) * Q := by
    dsimp [A]
    push_cast
    ring
  have hAcoord : A.re = (1 - τ) * q.re + τ * Q.re := by
    rw [hAeq]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hApos : 0 < A.re := by
    rw [hAcoord]
    exact additiveA_weighted_pos hu0 hτ0 huv hqre hQre
  have hAcone : -(ε * A.re) < (if upper then A.im else -A.im) := by
    have hAim : (if upper then A.im else -A.im) =
        (1 - τ) * (if upper then q.im else -q.im) +
          τ * (if upper then Q.im else -Q.im) := by
      rw [hAeq]
      cases upper <;> simp [Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
    rw [hAim, hAcoord]
    have hqmargin : 0 < (if upper then q.im else -q.im) + ε * q.re := by linarith [hqcone']
    have hQmargin : 0 < (if upper then Q.im else -Q.im) + ε * Q.re := by linarith [hQcone']
    have hw : 0 < (1 - τ) * ((if upper then q.im else -q.im) + ε * q.re) +
        τ * ((if upper then Q.im else -Q.im) + ε * Q.re) :=
      additiveA_weighted_pos hu0 hτ0 huv hqmargin hQmargin
    nlinarith

  let P : ℂ := A * starRingEnd ℂ q
  have hP_eq : P = ((1 - τ : ℝ) : ℂ) * (q * starRingEnd ℂ q) +
      (τ : ℂ) * (Q * starRingEnd ℂ q) := by
    dsimp [P]
    rw [hAeq]
    ring
  have hqqim : (q * starRingEnd ℂ q).im = 0 := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hPcoord : P.re = (1 - τ) * ‖q‖ ^ 2 + τ * (Q * starRingEnd ℂ q).re := by
    have hqq : (q * starRingEnd ℂ q).re = ‖q‖ ^ 2 := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
    rw [hP_eq]
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hqq]
  have hAsq : ‖A‖ ^ 2 = (1 - τ) ^ 2 * ‖q‖ ^ 2 + τ ^ 2 * ‖Q‖ ^ 2 +
      2 * ((1 - τ) * τ) * (Q * starRingEnd ℂ q).re := by
    rw [← Complex.normSq_eq_norm_sq, hAeq, Complex.normSq_add]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hcrossScale : (((((1 - τ : ℝ) : ℂ) * q) *
        starRingEnd ℂ ((τ : ℂ) * Q)).re) =
        ((1 - τ) * τ) * (Q * starRingEnd ℂ q).re := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.re_ofReal_mul, Complex.star_def] <;> ring
    rw [hcrossScale]
    ring
  let a : ℝ := (1 - τ) * ‖q‖
  let b : ℝ := τ * ‖Q‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA_sq_lower : (3 / 5 * (a + b)) ^ 2 ≤ ‖A‖ ^ 2 := by
    have hcross' : -(ε * ‖q‖ * ‖Q‖) ≤ (Q * starRingEnd ℂ q).re := hcross
    have hcrossweight : (-(1 / 4 : ℝ)) * a * b ≤
        2 * ((1 - τ) * τ) * (Q * starRingEnd ℂ q).re := by
      have hεhalf : 2 * ε ≤ (1 / 4 : ℝ) := by linarith
      have hfac : 0 ≤ (1 - τ) * τ := mul_nonneg hu0 hτ0
      have hmul := mul_le_mul_of_nonneg_left hcross'
        (by positivity : 0 ≤ 2 * ((1 - τ) * τ))
      have hscale := mul_le_mul_of_nonneg_right hεhalf
        (mul_nonneg hfac (mul_nonneg (norm_nonneg q) (norm_nonneg Q)))
      dsimp [a, b]
      nlinarith [hmul, hscale]
    have hbasic : (3 / 5 * (a + b)) ^ 2 ≤ a ^ 2 + b ^ 2 - (1 / 4 : ℝ) * a * b := by
      exact additiveA_segment_quadratic_lower ha hb
    have hexpand : a ^ 2 + b ^ 2 =
        (1 - τ) ^ 2 * ‖q‖ ^ 2 + τ ^ 2 * ‖Q‖ ^ 2 := by
      dsimp [a, b]
      ring
    calc
      (3 / 5 * (a + b)) ^ 2 ≤ a ^ 2 + b ^ 2 - (1 / 4 : ℝ) * a * b := hbasic
      _ ≤ a ^ 2 + b ^ 2 + 2 * ((1 - τ) * τ) * (Q * starRingEnd ℂ q).re := by
        calc
          a ^ 2 + b ^ 2 - (1 / 4 : ℝ) * a * b =
              (a ^ 2 + b ^ 2) + (-(1 / 4 : ℝ) * a * b) := by ring
          _ ≤ (a ^ 2 + b ^ 2) + 2 * ((1 - τ) * τ) * (Q * starRingEnd ℂ q).re :=
            add_le_add_right hcrossweight (a ^ 2 + b ^ 2)
      _ = (1 - τ) ^ 2 * ‖q‖ ^ 2 + τ ^ 2 * ‖Q‖ ^ 2 +
          2 * ((1 - τ) * τ) * (Q * starRingEnd ℂ q).re := by rw [hexpand]
      _ = ‖A‖ ^ 2 := hAsq.symm
  have hAnorm : 0 ≤ ‖A‖ := norm_nonneg A
  have hconvnonneg : 0 ≤ 3 / 5 * (a + b) := by positivity
  have hAnormlower := additiveA_nonneg_of_sq_le_sq hAnorm hA_sq_lower

  have hAactual : A = q + (τ : ℂ) * (Q - q) := rfl
  rw [← hAactual]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [a, b] using hAnormlower
  · exact hApos
  · exact hAcone
  · -- The action from `q` to the segment remains bounded below by its angle cone.
    have hrev : τ * ‖Q‖ ≤ ‖A‖ + (1 - τ) * ‖q‖ := by
      have hdecomp : (τ : ℂ) * Q = A - ((1 - τ : ℝ) : ℂ) * q := by
        rw [hAeq]
        ring
      have hcoeffNorm : ‖((1 - τ : ℝ) : ℂ)‖ = 1 - τ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hu0]
      calc
        τ * ‖Q‖ = ‖(τ : ℂ) * Q‖ := by simp [Real.norm_of_nonneg hτ0]
        _ = ‖A - ((1 - τ : ℝ) : ℂ) * q‖ := by rw [hdecomp]
        _ ≤ ‖A‖ + ‖((1 - τ : ℝ) : ℂ) * q‖ := norm_sub_le _ _
        _ = ‖A‖ + (1 - τ) * ‖q‖ := by rw [norm_mul, hcoeffNorm]
    have hP_lower : (1 - τ) * ‖q‖ ^ 2 - ε * τ * ‖q‖ * ‖Q‖ ≤ P.re := by
      rw [hPcoord]
      have hcrossP := mul_le_mul_of_nonneg_left hcross hτ0
      nlinarith [hcrossP]
    have hεle1 : ε ≤ 1 := by linarith
    have hPbase := additiveA_segment_product_lower hε0.le hεle1 hu0
      (norm_nonneg q) hrev
    exact hPbase.trans hP_lower

end Hilbert16.AdditiveA
