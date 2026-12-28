import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveB.PassageDefs
/-! # Geometry of the action path of the residual passage -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (inverseActionRoom)

private lemma smoothStep_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothStep x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [smoothStep]
    calc
      0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      _ = 3 * x ^ 2 - 2 * x ^ 3 := by ring
  · have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have heq : 1 - smoothStep x = (1 - x) ^ 2 * (1 + 2 * x) := by
      rw [smoothStep]
      ring
    have hnonneg : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma smoothStepDeriv_le_three_halves {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothStepDeriv x ≤ 3 / 2 := by
  have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
  rw [smoothStepDeriv]
  have hform : 6 * x * (1 - x) = 3 / 2 - (3 / 2) * (2 * x - 1) ^ 2 := by ring
  rw [hform]
  have hscaled : 0 ≤ (3 / 2 : ℝ) * (2 * x - 1) ^ 2 :=
    mul_nonneg (by norm_num) hsq
  linarith only [hscaled]

private lemma additiveB_cone_dot {κ : ℝ} {upper : Bool} {x y : ℂ}
    (hκ : 0 ≤ κ)
    (hxre : 0 < x.re) (hyre : 0 < y.re)
    (hxcone : -(κ * x.re) < Hilbert16.AdditiveA.sideIm upper x)
    (hycone : -(κ * y.re) < Hilbert16.AdditiveA.sideIm upper y) :
    -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
  let sx := Hilbert16.AdditiveA.sideIm upper x
  let sy := Hilbert16.AdditiveA.sideIm upper y
  have hdot : (x * starRingEnd ℂ y).re = x.re * y.re + sx * sy := by
    cases upper <;>
      simp [sx, sy, Hilbert16.AdditiveA.sideIm, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.star_def] <;> ring
  have hsxlow : -(κ * ‖x‖) < sx := by
    have hxn : x.re ≤ ‖x‖ := Complex.re_le_norm x
    have hscaled := mul_le_mul_of_nonneg_left hxn hκ
    calc
      -(κ * ‖x‖) ≤ -(κ * x.re) := neg_le_neg hscaled
      _ < sx := by simpa [sx] using hxcone
  have hsylow : -(κ * ‖y‖) < sy := by
    have hyn : y.re ≤ ‖y‖ := Complex.re_le_norm y
    have hscaled := mul_le_mul_of_nonneg_left hyn hκ
    calc
      -(κ * ‖y‖) ≤ -(κ * y.re) := neg_le_neg hscaled
      _ < sy := by simpa [sy] using hycone
  have hκnorm : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
  have hsxup : sx ≤ ‖x‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm x)
    cases upper with
    | true => simpa [sx, Hilbert16.AdditiveA.sideIm] using h.2
    | false =>
        dsimp [sx, Hilbert16.AdditiveA.sideIm]
        linarith
  have hsyup : sy ≤ ‖y‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm y)
    cases upper with
    | true => simpa [sy, Hilbert16.AdditiveA.sideIm] using h.2
    | false =>
        dsimp [sy, Hilbert16.AdditiveA.sideIm]
        linarith
  by_cases hxn : sx < 0
  · by_cases hyn : sy < 0
    · rw [hdot]
      have hprod : 0 ≤ sx * sy := mul_nonneg_of_nonpos_of_nonpos hxn.le hyn.le
      have hreal : 0 < x.re * y.re := mul_pos hxre hyre
      have hnorm0 : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
      linarith only [hprod, hreal, hnorm0]
    · have hy0 : 0 ≤ sy := le_of_not_gt hyn
      have hmul : -(κ * ‖x‖) * sy ≤ sx * sy :=
        mul_le_mul_of_nonneg_right hsxlow.le hy0
      have hnorm : -(κ * ‖x‖) * ‖y‖ ≤ -(κ * ‖x‖) * sy :=
        mul_le_mul_of_nonpos_left hsyup (by
          exact neg_nonpos.mpr (mul_nonneg hκ (norm_nonneg x)))
      rw [hdot]
      have hreal : 0 < x.re * y.re := mul_pos hxre hyre
      calc -(κ * ‖x‖ * ‖y‖) = -(κ * ‖x‖) * ‖y‖ := by ring
        _ ≤ -(κ * ‖x‖) * sy := hnorm
        _ ≤ sx * sy := hmul
        _ < x.re * y.re + sx * sy := by linarith only [hreal]
  · have hx0 : 0 ≤ sx := le_of_not_gt hxn
    by_cases hyn : sy < 0
    · have hmul : -(κ * ‖y‖) * sx ≤ sy * sx :=
        mul_le_mul_of_nonneg_right hsylow.le hx0
      have hnorm : -(κ * ‖y‖) * ‖x‖ ≤ -(κ * ‖y‖) * sx :=
        mul_le_mul_of_nonpos_left hsxup (by
          exact neg_nonpos.mpr (mul_nonneg hκ (norm_nonneg y)))
      rw [hdot]
      have hreal : 0 < x.re * y.re := mul_pos hxre hyre
      calc -(κ * ‖x‖ * ‖y‖) = -(κ * ‖y‖) * ‖x‖ := by ring
        _ ≤ -(κ * ‖y‖) * sx := hnorm
        _ ≤ sy * sx := hmul
        _ = sx * sy := by ring
        _ < x.re * y.re + sx * sy := by linarith only [hreal]
    · have hy0 : 0 ≤ sy := le_of_not_gt hyn
      rw [hdot]
      have hprod : 0 ≤ sx * sy := mul_nonneg hx0 hy0
      have hreal : 0 < x.re * y.re := mul_pos hxre hyre
      have hnorm0 : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
      linarith only [hprod, hreal, hnorm0]

private lemma additiveB_normSq_combo (x y : ℂ) (a b : ℝ) :
    ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 +
        2 * (a * b) * (y * starRingEnd ℂ x).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hcross : (((a : ℂ) * x) * starRingEnd ℂ ((b : ℂ) * y)).re =
      (a * b) * (y * starRingEnd ℂ x).re := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.re_ofReal_mul, Complex.star_def] <;> ring
  rw [hcross]
  ring

private lemma additiveB_normSq_side (upper : Bool) (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + (Hilbert16.AdditiveA.sideIm upper z) ^ 2 := by
  cases upper <;>
    simp [Complex.sq_norm, Complex.normSq_apply, Hilbert16.AdditiveA.sideIm] <;> ring

private lemma additiveB_weighted_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hy
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hax : 0 < a * x := mul_pos hap hx
    have hby : 0 ≤ b * y := mul_nonneg hb hy.le
    linarith

private lemma additiveB_weighted_ge {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : c ≤ x) (hy : c ≤ y) : c ≤ a * x + b * y := by
  calc
    c = (a + b) * c := by rw [hab]; ring
    _ = a * c + b * c := by ring
    _ ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma smoothStepDeriv_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothStepDeriv x ∈ Icc (0 : ℝ) (3 / 2) := by
  constructor
  · rw [smoothStepDeriv]
    exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2)
  · exact smoothStepDeriv_le_three_halves hx

private lemma additiveB_cone_combo {κ : ℝ} {upper : Bool} {x y : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : -(κ * x.re) < Hilbert16.AdditiveA.sideIm upper x)
    (hy : -(κ * y.re) < Hilbert16.AdditiveA.sideIm upper y) :
    -(κ * ((a : ℂ) * x + (b : ℂ) * y).re) <
      Hilbert16.AdditiveA.sideIm upper ((a : ℂ) * x + (b : ℂ) * y) := by
  let sx := Hilbert16.AdditiveA.sideIm upper x
  let sy := Hilbert16.AdditiveA.sideIm upper y
  have hreal : ((a : ℂ) * x + (b : ℂ) * y).re = a * x.re + b * y.re := by
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hside : Hilbert16.AdditiveA.sideIm upper ((a : ℂ) * x + (b : ℂ) * y) =
      a * sx + b * sy := by
    cases upper <;>
      simp [sx, sy, Hilbert16.AdditiveA.sideIm, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hxpos : 0 < sx + κ * x.re := by dsimp [sx]; linarith
  have hypos : 0 < sy + κ * y.re := by dsimp [sy]; linarith
  have hmargin : 0 < a * (sx + κ * x.re) + b * (sy + κ * y.re) :=
    additiveB_weighted_pos ha hb hab hxpos hypos
  rw [hreal, hside]
  linarith only [hmargin]

private lemma additiveB_segment_norm_lower {κ R : ℝ} {upper : Bool} {x y : ℂ} {t : ℝ}
    (hκ : 0 ≤ κ) (hκle : κ ≤ 1 / 256) (hR : 0 ≤ R)
    (hxre : 0 < x.re) (hyre : 0 < y.re)
    (hxcone : -(κ * x.re) < Hilbert16.AdditiveA.sideIm upper x)
    (hycone : -(κ * y.re) < Hilbert16.AdditiveA.sideIm upper y)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hxlow : 3 / 4 * R ≤ ‖x‖) (hylow : 3 / 4 * R ≤ ‖y‖) :
    21 / 40 * R ≤ ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y‖ := by
  let a := 1 - t
  let b := t
  have ha : 0 ≤ a := by dsimp [a]; linarith [ht.2]
  have hb : 0 ≤ b := by dsimp [b]; exact ht.1
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hdot := additiveB_cone_dot hκ hxre hyre hxcone hycone
  have hcombo := additiveB_normSq_combo x y a b
  have hcomm : (y * starRingEnd ℂ x).re = (x * starRingEnd ℂ y).re := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  have hcross : 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖)) ≤
      2 * (a * b) * (y * starRingEnd ℂ x).re := by
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left hdot.le (by positivity)
  have hsq : (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) ≤
      ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y‖ ^ 2 := by
    have hcombo' : ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 +
          2 * (a * b) * (y * starRingEnd ℂ x).re := by
      simpa [a, b] using hcombo
    rw [hcombo']
    have hsquare : 0 ≤ κ * (a * ‖x‖ - b * ‖y‖) ^ 2 :=
      mul_nonneg hκ (sq_nonneg _)
    have hiden : (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) +
        κ * (a * ‖x‖ - b * ‖y‖) ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 -
            2 * κ * (a * ‖x‖) * (b * ‖y‖) := by ring
    have htarget : (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) ≤
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 -
          2 * κ * (a * ‖x‖) * (b * ‖y‖) := by
      calc
        (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) ≤
            (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) +
              κ * (a * ‖x‖ - b * ‖y‖) ^ 2 := le_add_of_nonneg_right hsquare
        _ = a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 -
              2 * κ * (a * ‖x‖) * (b * ‖y‖) := hiden
    have hcross' : -2 * κ * (a * ‖x‖) * (b * ‖y‖) ≤
        2 * (a * b) * (y * starRingEnd ℂ x).re := by
      calc
        -2 * κ * (a * ‖x‖) * (b * ‖y‖) =
            2 * (a * b) * (-(κ * ‖x‖ * ‖y‖)) := by ring
        _ ≤ 2 * (a * b) * (y * starRingEnd ℂ x).re := hcross
    have hcrossLower : a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 -
        2 * κ * (a * ‖x‖) * (b * ‖y‖) ≤
          a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 +
            2 * (a * b) * (y * starRingEnd ℂ x).re := by
      linarith only [hcross']
    exact htarget.trans hcrossLower
  have hxsq : (3 / 4 * R) ^ 2 ≤ ‖x‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg x)).2 hxlow
  have hysq : (3 / 4 * R) ^ 2 ≤ ‖y‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg y)).2 hylow
  have hweights : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
    dsimp [a, b]
    have hidentity : (1 - t) ^ 2 + t ^ 2 = 1 / 2 + 2 * (t - 1 / 2) ^ 2 := by ring
    rw [hidentity]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  have hsum : ((3 / 4 * R) ^ 2) / 2 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hxsq (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hysq (sq_nonneg b)
    have hweightsSq := mul_le_mul_of_nonneg_right hweights (sq_nonneg (3 / 4 * R))
    have hweighted : (a ^ 2 + b ^ 2) * ((3 / 4 * R) ^ 2) ≤
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
      rw [add_mul]
      exact add_le_add h1 h2
    calc
      ((3 / 4 * R) ^ 2) / 2 = (1 / 2 : ℝ) * ((3 / 4 * R) ^ 2) := by ring
      _ ≤ (a ^ 2 + b ^ 2) * ((3 / 4 * R) ^ 2) := hweightsSq
      _ ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := hweighted
  have hfactor : (21 / 40 * R) ^ 2 ≤ (1 - κ) * (((3 / 4 * R) ^ 2) / 2) := by
    have hκlower : 1 - κ ≥ 255 / 256 := by linarith
    have hcoef : (21 / 40 : ℝ) ^ 2 ≤ (255 / 256) * ((3 / 4) ^ 2 / 2) := by norm_num
    have hcoefR : (21 / 40 * R) ^ 2 ≤
        (255 / 256) * (((3 / 4 * R) ^ 2) / 2) := by
      calc
        (21 / 40 * R) ^ 2 = (21 / 40 : ℝ) ^ 2 * R ^ 2 := by ring
        _ ≤ (255 / 256) * ((3 / 4) ^ 2 / 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg R)
        _ = (255 / 256) * (((3 / 4 * R) ^ 2) / 2) := by ring
    exact hcoefR.trans (mul_le_mul_of_nonneg_right hκlower (by positivity))
  have hnormsq : (21 / 40 * R) ^ 2 ≤
      ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y‖ ^ 2 := by
    exact le_trans hfactor (le_trans (mul_le_mul_of_nonneg_left hsum (by linarith)) hsq)
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hnormsq

private lemma additiveB_segment_norm_upper {x y : ℂ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y‖ ≤ (1 - t) * ‖x‖ + t * ‖y‖ := by
  calc
    ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y‖ ≤
        ‖((1 - t : ℝ) : ℂ) * x‖ + ‖(t : ℂ) * y‖ := norm_add_le _ _
    _ = ‖((1 - t : ℝ) : ℂ)‖ * ‖x‖ + ‖(t : ℂ)‖ * ‖y‖ := by rw [norm_mul, norm_mul]
    _ = |1 - t| * ‖x‖ + |t| * ‖y‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
    _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
      rw [abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]

/- Proof sketch. Put `L := Real.log ‖Q‖`, `S := M · log Q` (principal logarithm). From the
wide clock room: `θ < q.re` (so `0 < q.re`, `3 < ‖q‖`), `3‖q‖ < ‖Q‖` (so `9 < ‖Q‖`, `2 < L`),
`s L < (Q - q).re` with `s ≥ 2M + 1` (so `Q.re > q.re > 0`, and `2 M L + L < (Q - q).re`;
in particular `‖Q‖ ≥ (2M + 1) L`), and both clocks in the half-plane of the side enlarged by
`ε ≤ 1/512`. `S.re = M L`, `|S.im| ≤ M π / 2`, `‖S‖ ≤ M (L + 2) ≤ 2 M L < ‖Q‖` (`L > 2`).
(i) Real parts: on the first third `A - q = h S` with `h = smoothStep (3τ) ∈ [0,1]`; on the middle
third `A - q = S + h (Q - q - 2S)` has real part `≥ M L` (both `S.re` and `(Q - q - 2S).re`
are `≥ 0`); on the last `Q - A = (1 - h) S`. Symmetrically for `Q - A`.
`smoothStep` maps `[0,1]` onto `[0,1]` monotonically (`smoothStepDeriv ≥ 0` there).
(ii) Moduli: `A` is a convex combination of points of the convex set
`{w | 0 < w.re ∧ -(2ε w.re) < ±w.im}` containing `q`, `q + S`, `Q - S`, `Q` (`L ≥ log 4` makes the
direction of `S` close to the real axis); the angle between any two of its points is below
`π/2 + 4ε`, so `‖(1-h) u + h v‖² ≥ (1 - 4ε)((1-h)²‖u‖² + h²‖v‖²)`; with
`‖q + S‖, ‖Q - S‖ ≥ min (‖Q‖ / 4) (3‖q‖/4) = 3‖q‖/4` (`3‖q‖ < ‖Q‖`) this gives `‖q‖/2 ≤ ‖A‖`
(first third: `‖q + hS‖² ≥ ‖q‖² - 4hMε‖q‖ + h²M²L² ≥ ‖q‖²(1 - 4ε²/L²)`);
`‖A‖ ≤ max (‖q + S‖, ‖Q - S‖) ≤ ‖Q‖ + ‖S‖ ≤ 2‖Q‖`.
(iii) `(q, δ, A) ∈ inverseActionRoom`: `‖δ‖ < 1/64`, `‖q‖/2 < ‖A‖` (strict from (ii) and the
first-third estimate `‖A - q‖ ≤ ‖S‖`, or the angle bound), and `Re (A q̄) > -‖A‖‖q‖/2` since the
angle between `A` and `q` is below `π/2 + 4ε < 2π/3`.
(iv) Speed: `smoothStepDeriv ≤ 3/2` on `[0,1]`, so `‖A'‖ ≤ (9/2) max (‖S‖, ‖Q - q - 2S‖)`. -/
set_option maxHeartbeats 15000000 in
/-- Along the action path of margin `M` between clocks of the wide clock room: the path stays in the
room of the inverse action, between half the inner and twice the outer modulus, its real
part never decreases from `q` nor exceeds that of `Q`, it is at least `M log |Q|` from either
clock outside the adjacent third, it is exactly the smooth step times `M log |Q|` on the end
thirds, and its speed is bounded by nine times `|Q| + M (log |Q| + 2)`.
Source: `06-additive.tex:134–145`. -/
theorem additiveBActionPath_room {θ s ε M : ℝ} (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512) {upper : Bool} {q Q : ℂ}
    (hroom : (q, Q) ∈ additiveWideClockRoom θ s ε upper) {δ : ℂ} (hδ : ‖δ‖ < 1 / 1024)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (q, δ, additiveBActionPath M q Q τ) ∈ inverseActionRoom ∧
      ‖q‖ / 2 ≤ ‖additiveBActionPath M q Q τ‖ ∧ ‖additiveBActionPath M q Q τ‖ ≤ 2 * ‖Q‖ ∧
      0 ≤ (additiveBActionPath M q Q τ - q).re ∧ 0 ≤ (Q - additiveBActionPath M q Q τ).re ∧
      (1 / 3 ≤ τ → M * Real.log ‖Q‖ ≤ (additiveBActionPath M q Q τ - q).re) ∧
      (τ ≤ 2 / 3 → M * Real.log ‖Q‖ ≤ (Q - additiveBActionPath M q Q τ).re) ∧
      (τ ≤ 1 / 3 → (additiveBActionPath M q Q τ - q).re = smoothStep (3 * τ) * (M * Real.log ‖Q‖) ∧
        ‖additiveBActionPath M q Q τ - q‖ ≤ smoothStep (3 * τ) * (M * (Real.log ‖Q‖ + 2))) ∧
      (2 / 3 ≤ τ → (Q - additiveBActionPath M q Q τ).re =
          (1 - smoothStep (3 * τ - 2)) * (M * Real.log ‖Q‖) ∧
        ‖Q - additiveBActionPath M q Q τ‖ ≤
          (1 - smoothStep (3 * τ - 2)) * (M * (Real.log ‖Q‖ + 2))) ∧
      ‖additiveBActionPathDeriv M q Q τ‖ ≤ 9 * (‖Q‖ + M * (Real.log ‖Q‖ + 2)) := by
  change θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧ s * Real.log ‖Q‖ < (Q - q).re ∧
    -(ε * q.re) < (if upper then q.im else -q.im) ∧
    -(ε * Q.re) < (if upper then Q.im else -Q.im) at hroom
  rcases hroom with ⟨hqθ, hqQ, hqlog, hqside, hQside⟩
  have hqre : 2 < q.re := by linarith
  have hqnorm : 2 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQnorm : 8 < ‖Q‖ := by
    linarith [lt_of_lt_of_le (show 3 < q.re by linarith) (Complex.re_le_norm q)]
  have hexp1 : Real.exp 1 ≤ 14 / 5 := by
    calc
      Real.exp 1 ≤ (∑ m ∈ Finset.range 5, (1 : ℝ) ^ m / m.factorial) +
          (1 : ℝ) ^ 5 * (5 + 1) / ((5 : ℕ).factorial * 5) :=
        Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 14 / 5 := by norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp2 : Real.exp 2 < 8 := by
    have hmul : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hmul]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 1 * Real.exp 1 ≤ (14 / 5 : ℝ) * (14 / 5) :=
          mul_le_mul hexp1 hexp1 hpos.le (by norm_num)
      _ < 8 := by norm_num
  have hL : 2 < Real.log ‖Q‖ := by
    calc
      2 = Real.log (Real.exp 2) := by rw [Real.log_exp]
      _ < Real.log ‖Q‖ := Real.log_lt_log (Real.exp_pos _) (by linarith)
  set L : ℝ := Real.log ‖Q‖
  have hL' : 2 < L := by simpa [L] using hL
  have hLpos : 0 < L := by linarith
  have hQpos : 0 < ‖Q‖ := by positivity
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQpos
  have hqdiff : (2 * M + 1) * L < (Q - q).re := by
    have hsL : (2 * M + 1) * L ≤ s * L :=
      mul_le_mul_of_nonneg_right hs hLpos.le
    exact lt_of_le_of_lt hsL (by simpa [L] using hqlog)
  have hQre : q.re + (2 * M + 1) * L < Q.re := by
    rw [Complex.sub_re] at hqdiff
    linarith
  have hQrepos : 0 < Q.re := by
    apply lt_trans _ hQre
    positivity
  have hlogre : (Complex.log Q).re = L := by simp [L, Complex.log_re]
  have harg : |Q.arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr hQrepos.le
  have harg2 : |Q.arg| ≤ 2 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    linarith
  set S : ℂ := (M : ℂ) * Complex.log Q
  have hSre : S.re = M * L := by simp [S, hlogre]
  have hSim : S.im = M * Q.arg := by simp [S, Complex.log_im]
  have hlognorm : ‖Complex.log Q‖ ≤ L + 2 := by
    calc
      ‖Complex.log Q‖ ≤ |(Complex.log Q).re| + |(Complex.log Q).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = L + |Q.arg| := by simp [hlogre, Complex.log_im, abs_of_pos hLpos]
      _ ≤ L + 2 := by linarith
  have hMpos : 0 < M := by linarith
  have hSbound : ‖S‖ ≤ M * (L + 2) := by
    have hnormS : ‖S‖ = M * ‖Complex.log Q‖ := by
      simp [S, abs_of_nonneg hMpos.le]
    rw [hnormS]
    exact mul_le_mul_of_nonneg_left hlognorm hMpos.le
  have hSsmall : ‖S‖ ≤ 2 * M * L := by
    calc
      ‖S‖ ≤ M * (L + 2) := hSbound
      _ ≤ 2 * M * L := by
        have hLsum : L + 2 ≤ 2 * L := by linarith only [hL']
        calc M * (L + 2) ≤ M * (2 * L) := mul_le_mul_of_nonneg_left hLsum hMpos.le
          _ = 2 * M * L := by ring
  have hSltQ : ‖S‖ < ‖Q‖ := by
    have hML : 2 * M * L < (2 * M + 1) * L := by linarith only [hLpos]
    calc
      ‖S‖ ≤ 2 * M * L := hSsmall
      _ < (2 * M + 1) * L := hML
      _ < Q.re := by linarith
      _ ≤ ‖Q‖ := Complex.re_le_norm Q
  let κ : ℝ := 1 / 256
  let qIm : ℝ := if upper then q.im else -q.im
  let QIm : ℝ := if upper then Q.im else -Q.im
  let α : ℝ := if upper then Q.arg else -Q.arg
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hκpos : 0 < κ := by dsimp [κ]; positivity
  have hκle : κ ≤ 1 / 256 := by rfl
  have hεκ : ε ≤ κ := by dsimp [κ]; linarith [hε]
  have harglt : |Q.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQrepos)
  have hargbounds := abs_lt.mp harglt
  have hαrange : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [α]
    split_ifs with hu
    · exact hargbounds
    · constructor <;> linarith
  have hαtan : Real.tan α = QIm / Q.re := by
    cases upper <;> simp [α, QIm, Complex.tan_arg, Real.tan_neg] <;> ring
  have hQImLower : -(ε * Q.re) < QIm := by
    simpa [QIm, mul_comm] using hQside
  have hαtanLower : -ε < Real.tan α := by
    rw [hαtan]
    exact (lt_div_iff₀ hQrepos).2 (by simpa [mul_comm] using hQImLower)
  let β : ℝ := Real.arctan (-ε)
  have hβrange : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Real.arctan_mem_Ioo _
  have htanβ : Real.tan β = -ε := by simp [β]
  have hβα : β < α := by
    by_contra h
    have hαβ : α ≤ β := le_of_not_gt h
    have hmono := Real.strictMonoOn_tan.monotoneOn hαrange hβrange hαβ
    rw [htanβ] at hmono
    linarith [hαtanLower]
  have hαlower : -ε < α := by
    exact (Real.self_lt_arctan (by linarith [hε0] : -ε < 0)).trans hβα
  have hqcone : -(κ * q.re) < qIm := by
    have hscaled := mul_le_mul_of_nonneg_right hεκ (by positivity : 0 ≤ q.re)
    calc
      -(κ * q.re) ≤ -(ε * q.re) := neg_le_neg hscaled
      _ < qIm := by simpa [qIm, mul_comm] using hqside
  have hQcone : -(κ * Q.re) < QIm := by
    have hscaled := mul_le_mul_of_nonneg_right hεκ hQrepos.le
    calc
      -(κ * Q.re) ≤ -(ε * Q.re) := neg_le_neg hscaled
      _ < QIm := hQImLower
  let SIm : ℝ := Hilbert16.AdditiveA.sideIm upper S
  have hSIm : SIm = M * α := by
    cases upper <;> simp [SIm, Hilbert16.AdditiveA.sideIm, S, α, hSim]
  have hκL : ε < κ * L := by dsimp [κ]; linarith only [hε, hL']
  have hScone : -(κ * S.re) < SIm := by
    rw [hSre, hSIm]
    have hαscaled := mul_lt_mul_of_pos_left hαlower hMpos
    have hκscaled := mul_lt_mul_of_pos_right hκL hMpos
    have hαscaled' : -ε * M < M * α := by
      calc -ε * M = M * (-ε) := by ring
        _ < M * α := hαscaled
    calc
      -(κ * (M * L)) = -((κ * L) * M) := by ring
      _ < -(ε * M) := neg_lt_neg hκscaled
      _ = -ε * M := by ring
      _ < M * α := hαscaled'
  let U : ℂ := q + S
  let V : ℂ := Q - S
  have hUre : U.re = q.re + M * L := by simp [U, hSre]
  have hUrepos : 0 < U.re := by rw [hUre]; positivity
  have hVre : V.re = Q.re - M * L := by simp [V, hSre]
  have hVreHalf : Q.re / 2 < V.re := by
    have hML : 2 * M * L < (2 * M + 1) * L := by linarith only [hLpos]
    have hQre' : (2 * M + 1) * L < Q.re := by linarith only [hQre, hqre]
    have h2ML : 2 * M * L < Q.re := lt_trans hML hQre'
    rw [hVre]
    linarith only [h2ML]
  have hVrePos : 0 < V.re := lt_trans (by positivity) hVreHalf
  have hQreM : 4 * M < Q.re := by
    have hcoef : 0 < 2 * M + 1 := by linarith only [hM]
    have hfourM : 4 * M < (2 * M + 1) * 2 := by
      rw [show (2 * M + 1) * 2 = 4 * M + 2 by ring]
      linarith
    have hLmul : (2 * M + 1) * 2 < (2 * M + 1) * L :=
      mul_lt_mul_of_pos_left hL' hcoef
    have hQre' : (2 * M + 1) * L < Q.re := by linarith only [hQre, hqre]
    exact lt_trans hfourM (lt_trans hLmul hQre')
  have hMratio : M / Q.re ≤ 1 / 4 := by
    apply (div_le_iff₀ hQrepos).2
    linarith only [hQreM]
  have hsideU : Hilbert16.AdditiveA.sideIm upper U = qIm + M * α := by
    cases upper <;>
      simp [U, qIm, Hilbert16.AdditiveA.sideIm, S, hSim, α] <;> ring
  have hUcone : -(κ * U.re) < Hilbert16.AdditiveA.sideIm upper U := by
    rw [hUre, hsideU]
    have hqm : 0 < qIm + κ * q.re := by linarith [hqcone]
    have hsm : 0 < M * α + κ * (M * L) := by
      have hαscaled := mul_lt_mul_of_pos_left hαlower hMpos
      have hκscaled := mul_lt_mul_of_pos_right hκL hMpos
      linarith only [hαscaled, hκscaled]
    have hsum : 0 < (qIm + M * α) + κ * (q.re + M * L) := by
      have hqterm : 0 < qIm + κ * q.re := hqm
      have hsterm : 0 < M * α + κ * (M * L) := hsm
      calc
        0 < (qIm + κ * q.re) + (M * α + κ * (M * L)) := add_pos hqterm hsterm
        _ = (qIm + M * α) + κ * (q.re + M * L) := by ring
    linarith only [hsum]
  have hqrePos : 0 < q.re := by linarith
  have hUdot := additiveB_cone_dot (κ := κ) (upper := upper) (x := q) (y := S) hκ0
    hqrePos (by rw [hSre]; positivity) hqcone hScone
  have hUSym : (S * starRingEnd ℂ q).re = (q * starRingEnd ℂ S).re := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  have hUnormsq : ‖U‖ ^ 2 = ‖q‖ ^ 2 + ‖S‖ ^ 2 + 2 * (S * starRingEnd ℂ q).re := by
    simpa [U] using additiveB_normSq_combo q S 1 1
  have hUlowSq : (3 / 4 * ‖q‖) ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [hUnormsq]
    have hdot : -(κ * ‖q‖ * ‖S‖) ≤ (S * starRingEnd ℂ q).re := by
      rw [hUSym]
      exact hUdot.le
    have hcomplete : (1 - κ ^ 2) * ‖q‖ ^ 2 ≤
        ‖q‖ ^ 2 + ‖S‖ ^ 2 - 2 * κ * ‖q‖ * ‖S‖ := by
      have hsquare : 0 ≤ (‖S‖ - κ * ‖q‖) ^ 2 := sq_nonneg _
      have hidentity : (1 - κ ^ 2) * ‖q‖ ^ 2 +
          (‖S‖ - κ * ‖q‖) ^ 2 =
            ‖q‖ ^ 2 + ‖S‖ ^ 2 - 2 * κ * ‖q‖ * ‖S‖ := by ring
      calc
        (1 - κ ^ 2) * ‖q‖ ^ 2 ≤
            (1 - κ ^ 2) * ‖q‖ ^ 2 + (‖S‖ - κ * ‖q‖) ^ 2 :=
              le_add_of_nonneg_right hsquare
        _ = ‖q‖ ^ 2 + ‖S‖ ^ 2 - 2 * κ * ‖q‖ * ‖S‖ := hidentity
    have hκsq : κ ^ 2 ≤ 1 / 16 := by
      norm_num [κ]
    have hbase : (1 - κ ^ 2) * ‖q‖ ^ 2 ≤
        ‖q‖ ^ 2 + ‖S‖ ^ 2 + 2 * (S * starRingEnd ℂ q).re := by
      calc
        (1 - κ ^ 2) * ‖q‖ ^ 2 ≤ ‖q‖ ^ 2 + ‖S‖ ^ 2 - 2 * κ * ‖q‖ * ‖S‖ := hcomplete
        _ ≤ ‖q‖ ^ 2 + ‖S‖ ^ 2 + 2 * (S * starRingEnd ℂ q).re := by
          have hdot2 := mul_le_mul_of_nonneg_left hdot (by norm_num : (0 : ℝ) ≤ 2)
          calc
            ‖q‖ ^ 2 + ‖S‖ ^ 2 - 2 * κ * ‖q‖ * ‖S‖ =
                ‖q‖ ^ 2 + ‖S‖ ^ 2 + 2 * (-(κ * ‖q‖ * ‖S‖)) := by ring
            _ = 2 * (-(κ * ‖q‖ * ‖S‖)) + (‖q‖ ^ 2 + ‖S‖ ^ 2) := by ring
            _ ≤ 2 * (S * starRingEnd ℂ q).re + (‖q‖ ^ 2 + ‖S‖ ^ 2) :=
              add_le_add_left hdot2 (‖q‖ ^ 2 + ‖S‖ ^ 2)
            _ = ‖q‖ ^ 2 + ‖S‖ ^ 2 + 2 * (S * starRingEnd ℂ q).re := by ring
    have htarget : (3 / 4 * ‖q‖) ^ 2 ≤ (1 - κ ^ 2) * ‖q‖ ^ 2 := by
      have hcoef : (3 / 4 : ℝ) ^ 2 ≤ 1 - κ ^ 2 := by linarith only [hκsq]
      calc (3 / 4 * ‖q‖) ^ 2 = (3 / 4 : ℝ) ^ 2 * ‖q‖ ^ 2 := by ring
        _ ≤ (1 - κ ^ 2) * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖q‖)
    exact htarget.trans hbase
  have hUlow : 3 / 4 * ‖q‖ ≤ ‖U‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg U)).mp hUlowSq
  have hsideV : Hilbert16.AdditiveA.sideIm upper V = QIm - M * α := by
    cases upper <;>
      simp [V, QIm, Hilbert16.AdditiveA.sideIm, S, hSim, α] <;> ring
  have hMltQre : M < Q.re := by linarith only [hQreM, hMpos]
  have hVcone : -(κ * V.re) < Hilbert16.AdditiveA.sideIm upper V := by
    by_cases hαnonneg : 0 ≤ α
    · have htanNonneg : 0 ≤ Real.tan α :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hαnonneg hαrange.2.le
      have hQImNonneg : 0 ≤ QIm := by
        rw [hαtan] at htanNonneg
        rw [div_nonneg_iff] at htanNonneg
        rcases htanNonneg with ⟨h, _⟩ | ⟨_, hnegre⟩
        · exact h
        · linarith
      have hαleTan : α ≤ Real.tan α := Real.le_tan hαnonneg hαrange.2
      have hMαTan : M * α ≤ M * Real.tan α :=
        mul_le_mul_of_nonneg_left hαleTan hMpos.le
      rw [hαtan] at hMαTan
      have hscaled : M * (QIm / Q.re) ≤ (1 / 4) * QIm := by
        have heq : M * (QIm / Q.re) = (M / Q.re) * QIm := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hMratio hQImNonneg
      have hsideVnonneg : 0 ≤ Hilbert16.AdditiveA.sideIm upper V := by
        rw [hsideV]
        have hMalphaQuarter : M * α ≤ (1 / 4 : ℝ) * QIm := hMαTan.trans hscaled
        linarith only [hMalphaQuarter, hQImNonneg]
      have hκV : 0 < κ * V.re := mul_pos hκpos hVrePos
      linarith
    · have hαneg : α < 0 := lt_of_not_ge hαnonneg
      have hsideVgt : QIm < Hilbert16.AdditiveA.sideIm upper V := by
        rw [hsideV]
        have hMalpha : M * α < 0 := mul_neg_of_pos_of_neg hMpos hαneg
        linarith only [hMalpha]
      have hεQ : ε * Q.re ≤ (1 / 512 : ℝ) * Q.re :=
        mul_le_mul_of_nonneg_right hε hQrepos.le
      have hκV : (1 / 512 : ℝ) * Q.re < κ * V.re := by
        have hmult := mul_lt_mul_of_pos_left hVreHalf
          (by norm_num : (0 : ℝ) < 1 / 256)
        dsimp [κ]
        calc
          (1 / 512 : ℝ) * Q.re = (1 / 256 : ℝ) * (Q.re / 2) := by ring
          _ < (1 / 256 : ℝ) * V.re := hmult
      have hεLt : ε * Q.re < κ * V.re := lt_of_le_of_lt hεQ hκV
      have hneg : -(κ * V.re) < -(ε * Q.re) := neg_lt_neg hεLt
      exact hneg.trans (hQImLower.trans hsideVgt)
  have hSnonneg : 0 ≤ ‖S‖ := norm_nonneg S
  have hUup : ‖U‖ < 2 * ‖Q‖ := by
    have hqquarter : ‖q‖ < ‖Q‖ / 3 := by linarith [hqQ]
    calc
      ‖U‖ ≤ ‖q‖ + ‖S‖ := by simpa [U] using norm_add_le q S
      _ < 2 * ‖Q‖ := by linarith [hSltQ]
  have hVup : ‖V‖ < 2 * ‖Q‖ := by
    calc
      ‖V‖ ≤ ‖Q‖ + ‖S‖ := by simpa [V] using norm_sub_le Q S
      _ < 2 * ‖Q‖ := by linarith [hSltQ]
  have hVlow : 3 / 4 * ‖q‖ ≤ ‖V‖ := by
    by_cases hαnonneg : 0 ≤ α
    · have htanNonneg : 0 ≤ Real.tan α :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hαnonneg hαrange.2.le
      have hQImNonneg : 0 ≤ QIm := by
        rw [hαtan] at htanNonneg
        rw [div_nonneg_iff] at htanNonneg
        rcases htanNonneg with ⟨h, _⟩ | ⟨_, hnegre⟩
        · exact h
        · linarith
      have hαleTan : α ≤ Real.tan α := Real.le_tan hαnonneg hαrange.2
      have hMαTan : M * α ≤ M * Real.tan α :=
        mul_le_mul_of_nonneg_left hαleTan hMpos.le
      rw [hαtan] at hMαTan
      have hscaled : M * (QIm / Q.re) ≤ (1 / 4) * QIm := by
        have heq : M * (QIm / Q.re) = (M / Q.re) * QIm := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hMratio hQImNonneg
      have hsideVlo : 3 / 4 * QIm ≤ Hilbert16.AdditiveA.sideIm upper V := by
        rw [hsideV]
        have hMalphaQuarter : M * α ≤ (1 / 4 : ℝ) * QIm := hMαTan.trans hscaled
        linarith only [hMalphaQuarter]
      have hVnormsq := additiveB_normSq_side upper V
      have hQnormsq := additiveB_normSq_side upper Q
      have hVreSq : (Q.re / 2) ^ 2 ≤ V.re ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).2 hVreHalf.le
      have hVimSq : (3 / 4 * QIm) ^ 2 ≤
          (Hilbert16.AdditiveA.sideIm upper V) ^ 2 := by
        apply (sq_le_sq₀ (by positivity) (le_trans (by positivity) hsideVlo)).2
        exact hsideVlo
      have hQnormsq' : ‖Q‖ ^ 2 = Q.re ^ 2 + QIm ^ 2 := by
        simpa [QIm, Hilbert16.AdditiveA.sideIm] using hQnormsq
      have hVnormHalfSq : (‖Q‖ / 2) ^ 2 ≤ ‖V‖ ^ 2 := by
        have hQhalfSq : (‖Q‖ / 2) ^ 2 = ‖Q‖ ^ 2 / 4 := by ring
        rw [hQhalfSq, hQnormsq', hVnormsq]
        have hQreSq : Q.re ^ 2 / 4 ≤ V.re ^ 2 := by
          calc Q.re ^ 2 / 4 = (Q.re / 2) ^ 2 := by ring
            _ ≤ V.re ^ 2 := hVreSq
        have hcoef : (1 : ℝ) / 4 ≤ (3 / 4) ^ 2 := by norm_num
        have hQImSq : QIm ^ 2 / 4 ≤
            (Hilbert16.AdditiveA.sideIm upper V) ^ 2 := by
          calc QIm ^ 2 / 4 = (1 / 4 : ℝ) * QIm ^ 2 := by ring
            _ ≤ (3 / 4 : ℝ) ^ 2 * QIm ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg QIm)
            _ = (3 / 4 * QIm) ^ 2 := by ring
            _ ≤ (Hilbert16.AdditiveA.sideIm upper V) ^ 2 := hVimSq
        linarith only [hQreSq, hQImSq]
      have hVnormHalf : ‖Q‖ / 2 ≤ ‖V‖ :=
        (sq_le_sq₀ (by positivity) (norm_nonneg V)).mp hVnormHalfSq
      linarith [hqQ]
    · have hαneg : α < 0 := lt_of_not_ge hαnonneg
      have hQImNonpos : QIm ≤ 0 := by
        cases upper with
        | true =>
            have hargneg : Q.arg < 0 := by simpa [α] using hαneg
            have himneg : Q.im < 0 := Complex.arg_neg_iff.mp hargneg
            simpa [QIm] using himneg.le
        | false =>
            have hargpos : 0 < Q.arg := by dsimp [α] at hαneg; linarith
            have himnonneg : 0 ≤ Q.im :=
              Complex.arg_nonneg_iff.mp hargpos.le
            simpa [QIm] using (neg_nonpos.mpr himnonneg)
      have hQImUpper : QIm ≤ ε * Q.re := by linarith [hQImNonpos]
      have hQImAbs : |QIm| ≤ ε * Q.re :=
        abs_le.mpr ⟨by linarith [hQImLower], hQImUpper⟩
      have himAbs : |Q.im| = |QIm| := by cases upper <;> simp [QIm, abs_neg]
      have hQnormUpper : ‖Q‖ < 2 * Q.re := by
        calc
          ‖Q‖ ≤ |Q.re| + |Q.im| := Complex.norm_le_abs_re_add_abs_im Q
          _ = Q.re + |QIm| := by rw [abs_of_pos hQrepos, himAbs]
          _ ≤ Q.re + ε * Q.re := by linarith only [hQImAbs]
          _ < 2 * Q.re := by
            have hcoef : 1 + ε < 2 := by linarith only [hε]
            have hmul := mul_lt_mul_of_pos_right hcoef hQrepos
            calc Q.re + ε * Q.re = (1 + ε) * Q.re := by ring
              _ < 2 * Q.re := hmul
      have hVnormQquarter : ‖Q‖ / 4 < V.re := by linarith [hVreHalf, hQnormUpper]
      have hVnormQ : ‖Q‖ / 4 ≤ ‖V‖ :=
        le_trans hVnormQquarter.le (Complex.re_le_norm V)
      linarith [hqQ]
  let A : ℂ := additiveBActionPath M q Q τ
  let t : ℝ := if τ ≤ (3 : ℝ)⁻¹ then smoothStep (3 * τ) else
    if τ ≤ 2 / 3 then smoothStep (3 * τ - 1) else smoothStep (3 * τ - 2)
  let X : ℂ := if τ ≤ (3 : ℝ)⁻¹ then q else if τ ≤ 2 / 3 then U else V
  let Y : ℂ := if τ ≤ (3 : ℝ)⁻¹ then U else if τ ≤ 2 / 3 then V else Q
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · have harg : 3 * τ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact mul_nonneg (by norm_num) hτ.1
        · have hfirst' : τ ≤ 1 / 3 := by simpa [one_div] using hfirst
          calc 3 * τ ≤ 3 * (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_left hfirst' (by norm_num)
            _ = 1 := by norm_num
      have htEq : t = smoothStep (3 * τ) := by
        dsimp [t]
        rw [if_pos hfirst]
      rw [htEq]
      exact smoothStep_mem_Icc harg
    · by_cases hmid : τ ≤ 2 / 3
      · have harg : 3 * τ - 1 ∈ Icc (0 : ℝ) 1 := by
          have hfirstAction : ¬τ ≤ 1 / 3 := by simpa [one_div] using hfirst
          have hτlower : 1 / 3 < τ := lt_of_not_ge hfirstAction
          constructor <;> linarith [hτlower, hmid]
        have htEq : t = smoothStep (3 * τ - 1) := by
          dsimp [t]
          rw [if_neg hfirst, if_pos hmid]
        rw [htEq]
        exact smoothStep_mem_Icc harg
      · have harg : 3 * τ - 2 ∈ Icc (0 : ℝ) 1 := by
          have hτlower : 2 / 3 < τ := lt_of_not_ge hmid
          constructor <;> linarith [hτlower, hτ.2]
        have htEq : t = smoothStep (3 * τ - 2) := by
          dsimp [t]
          rw [if_neg hfirst, if_neg hmid]
        rw [htEq]
        exact smoothStep_mem_Icc harg
  have hAeq : A = ((1 - t : ℝ) : ℂ) * X + (t : ℂ) * Y := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · dsimp [A, additiveBActionPath, t, X, Y, U, S]
      have hfirstAction : τ ≤ 1 / 3 := by simpa [one_div] using hfirst
      simp only [if_pos hfirst, if_pos hfirstAction]
      push_cast
      ring
    · by_cases hmid : τ ≤ 2 / 3
      · dsimp [A, additiveBActionPath, t, X, Y, U, V, S]
        have hfirstAction : ¬τ ≤ 1 / 3 := by simpa [one_div] using hfirst
        simp only [if_neg hfirst, if_neg hfirstAction, if_pos hmid]
        push_cast
        ring
      · dsimp [A, additiveBActionPath, t, X, Y, U, V, S]
        have hfirstAction : ¬τ ≤ 1 / 3 := by simpa [one_div] using hfirst
        simp only [if_neg hfirst, if_neg hfirstAction, if_neg hmid]
        push_cast
        ring
  have hqrePos : 0 < q.re := by linarith
  have hqLow : 3 / 4 * ‖q‖ ≤ ‖q‖ := by
    calc 3 / 4 * ‖q‖ ≤ 1 * ‖q‖ :=
          mul_le_mul_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 1) (norm_nonneg q)
      _ = ‖q‖ := by norm_num
  have hQLow : 3 / 4 * ‖q‖ ≤ ‖Q‖ := by linarith [hqQ]
  have hqUpper : ‖q‖ ≤ 2 * ‖Q‖ := by linarith [hqQ, norm_nonneg Q]
  have hQUpper : ‖Q‖ ≤ 2 * ‖Q‖ := by
    have h := norm_nonneg Q
    linarith only [h]
  have hMLpos : 0 < M * L := mul_pos hMpos hLpos
  have hUrealLow : q.re ≤ U.re := by rw [hUre]; linarith
  have hVrealLow : q.re ≤ V.re := by
    rw [hVre]
    have hMcoef : M ≤ 2 * M + 1 := by linarith [hM]
    have hML : M * L ≤ (2 * M + 1) * L :=
      mul_le_mul_of_nonneg_right hMcoef hLpos.le
    linarith [hQre]
  have hVrealHigh : V.re ≤ Q.re := by rw [hVre]; linarith
  have hUVreal : U.re ≤ V.re := by
    rw [hUre, hVre]
    have h2ML : 2 * M * L ≤ (2 * M + 1) * L := by
      have hcoeff : 2 * M ≤ 2 * M + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hcoeff hLpos.le
    rw [Complex.sub_re] at hqdiff
    linarith [hqdiff, h2ML]
  have hXre : 0 < X.re := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [X, hfirst] using hqrePos
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [X, hfirst, hmid] using hUrepos
      · simpa [X, hfirst, hmid] using hVrePos
  have hYre : 0 < Y.re := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [Y, hfirst] using hUrepos
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [Y, hfirst, hmid] using hVrePos
      · simpa [Y, hfirst, hmid] using hQrepos
  have hXcone : -(κ * X.re) < Hilbert16.AdditiveA.sideIm upper X := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · have hqcone' : -(κ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
        simpa [qIm, Hilbert16.AdditiveA.sideIm] using hqcone
      simpa [X, hfirst] using hqcone'
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [X, hfirst, hmid] using hUcone
      · simpa [X, hfirst, hmid] using hVcone
  have hYcone : -(κ * Y.re) < Hilbert16.AdditiveA.sideIm upper Y := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [Y, hfirst] using hUcone
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [Y, hfirst, hmid] using hVcone
      · have hQcone' : -(κ * Q.re) < Hilbert16.AdditiveA.sideIm upper Q := by
          simpa [QIm, Hilbert16.AdditiveA.sideIm] using hQcone
        simpa [Y, hfirst, hmid] using hQcone'
  have hXlow : 3 / 4 * ‖q‖ ≤ ‖X‖ := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [X, hfirst] using hqLow
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [X, hfirst, hmid] using hUlow
      · simpa [X, hfirst, hmid] using hVlow
  have hYlow : 3 / 4 * ‖q‖ ≤ ‖Y‖ := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [Y, hfirst] using hUlow
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [Y, hfirst, hmid] using hVlow
      · simpa [Y, hfirst, hmid] using hQLow
  have hXup : ‖X‖ ≤ 2 * ‖Q‖ := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [X, hfirst] using hqUpper
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [X, hfirst, hmid] using hUup.le
      · simpa [X, hfirst, hmid] using hVup.le
  have hYup : ‖Y‖ ≤ 2 * ‖Q‖ := by
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · simpa [Y, hfirst] using hUup.le
    · by_cases hmid : τ ≤ 2 / 3
      · simpa [Y, hfirst, hmid] using hVup.le
      · simpa [Y, hfirst, hmid] using hQUpper
  have hAlowStrong : 21 / 40 * ‖q‖ ≤ ‖A‖ := by
    rw [hAeq]
    exact additiveB_segment_norm_lower hκ0 hκle (norm_nonneg q) hXre hYre
      hXcone hYcone ht hXlow hYlow
  have hAup : ‖A‖ ≤ 2 * ‖Q‖ := by
    rw [hAeq]
    calc
      ‖((1 - t : ℝ) : ℂ) * X + (t : ℂ) * Y‖ ≤ (1 - t) * ‖X‖ + t * ‖Y‖ :=
        additiveB_segment_norm_upper ht
      _ ≤ 2 * ‖Q‖ := by
        calc
          (1 - t) * ‖X‖ + t * ‖Y‖ ≤
              (1 - t) * (2 * ‖Q‖) + t * (2 * ‖Q‖) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hXup (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left hYup ht.1)
          _ = 2 * ‖Q‖ := by ring
  have hAcone : -(κ * A.re) < Hilbert16.AdditiveA.sideIm upper A := by
    rw [hAeq]
    exact additiveB_cone_combo (by linarith [ht.2]) ht.1 (by ring) hXcone hYcone
  have hARe : A.re = (1 - t) * X.re + t * Y.re := by
    rw [hAeq]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hArealLow : 0 ≤ (A - q).re := by
    rw [Complex.sub_re]
    have hXlower : q.re ≤ X.re := by
      by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
      · simp [X, hfirst]
      · by_cases hmid : τ ≤ 2 / 3
        · simpa [X, hfirst, hmid] using hUrealLow
        · simpa [X, hfirst, hmid] using hVrealLow
    have hYlower : q.re ≤ Y.re := by
      by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
      · simpa [Y, hfirst] using hUrealLow
      · by_cases hmid : τ ≤ 2 / 3
        · simpa [Y, hfirst, hmid] using hVrealLow
        · have hqQre : q.re ≤ Q.re := by linarith [hQre]
          simpa [Y, hfirst, hmid] using hqQre
    have hab : (1 - t) + t = 1 := by ring
    have hsum : 0 ≤ (1 - t) * (X.re - q.re) + t * (Y.re - q.re) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hXlower))
        (mul_nonneg ht.1 (sub_nonneg.mpr hYlower))
    have hrewrite : (1 - t) * (X.re - q.re) + t * (Y.re - q.re) =
        (1 - t) * X.re + t * Y.re - q.re := by rw [← hab]; ring
    rw [hARe, ← hrewrite]
    exact hsum
  have hArealHigh : 0 ≤ (Q - A).re := by
    rw [Complex.sub_re]
    have hqQre : q.re ≤ Q.re := by
      have hcoef : 0 ≤ (2 * M + 1) * L := mul_nonneg (by linarith [hM]) hLpos.le
      linarith [hQre, hcoef]
    have hXupper : X.re ≤ Q.re := by
      by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
      · simpa [X, hfirst] using hqQre
      · by_cases hmid : τ ≤ 2 / 3
        · simpa [X, hfirst, hmid] using hUVreal.trans hVrealHigh
        · simpa [X, hfirst, hmid] using hVrealHigh
    have hYupper : Y.re ≤ Q.re := by
      by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
      · simpa [Y, hfirst] using hUVreal.trans hVrealHigh
      · by_cases hmid : τ ≤ 2 / 3
        · simpa [Y, hfirst, hmid] using hVrealHigh
        · simpa [Y, hfirst, hmid] using (le_refl Q.re)
    have hab : (1 - t) + t = 1 := by ring
    have hsum : 0 ≤ (1 - t) * (Q.re - X.re) + t * (Q.re - Y.re) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hXupper))
        (mul_nonneg ht.1 (sub_nonneg.mpr hYupper))
    have hrewrite : (1 - t) * (Q.re - X.re) + t * (Q.re - Y.re) =
        Q.re - ((1 - t) * X.re + t * Y.re) := by rw [← hab]; ring
    rw [hARe, ← hrewrite]
    exact hsum
  have hAlow : ‖q‖ / 2 ≤ ‖A‖ := by linarith [hAlowStrong]
  have hAmodStrict : ‖q‖ / 2 < ‖A‖ := by
    have hqn : 0 < ‖q‖ := by linarith [hqnorm]
    have hfrac : ‖q‖ / 2 < 21 / 40 * ‖q‖ := by linarith only [hqn]
    exact hfrac.trans_le hAlowStrong
  have hδ64 : ‖δ‖ < 1 / 64 := by linarith [hδ]
  have hqconeComplex : -(κ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
    simpa [qIm, Hilbert16.AdditiveA.sideIm] using hqcone
  have hArealPos : 0 < A.re := by
    rw [Complex.sub_re] at hArealLow
    linarith [hqrePos]
  have hAqdot := additiveB_cone_dot (κ := κ) (upper := upper) (x := A) (y := q)
    hκ0 hArealPos hqrePos hAcone hqconeComplex
  have hroomA : (q, δ, A) ∈ inverseActionRoom := by
    change ‖δ‖ < 1 / 64 ∧ ‖q‖ / 2 < ‖A‖ ∧
      -(‖A‖ * ‖q‖ / 2) < (A * starRingEnd ℂ q).re
    refine ⟨hδ64, hAmodStrict, ?_⟩
    have hcoef : κ < 1 / 2 := by dsimp [κ]; norm_num
    have hqnormpos : 0 < ‖q‖ := by linarith [hqnorm]
    have hAnormpos : 0 < ‖A‖ := lt_trans (by positivity) hAmodStrict
    have hprodpos : 0 < ‖A‖ * ‖q‖ := mul_pos hAnormpos hqnormpos
    have hcoefmul : κ * (‖A‖ * ‖q‖) < (1 / 2) * (‖A‖ * ‖q‖) :=
      mul_lt_mul_of_pos_right hcoef hprodpos
    have hneg := neg_lt_neg hcoefmul
    calc
      -(‖A‖ * ‖q‖ / 2) = -((1 / 2) * (‖A‖ * ‖q‖)) := by ring
      _ < -(κ * (‖A‖ * ‖q‖)) := hneg
      _ = -(κ * ‖A‖ * ‖q‖) := by ring
      _ < (A * starRingEnd ℂ q).re := hAqdot
  have hab : (1 - t) + t = 1 := by ring
  have hAoff : (A - q).re =
      (1 - t) * (X.re - q.re) + t * (Y.re - q.re) := by
    rw [Complex.sub_re, hARe]
    calc
      (1 - t) * X.re + t * Y.re - q.re =
          ((1 - t) + t - 1) * q.re +
            ((1 - t) * (X.re - q.re) + t * (Y.re - q.re)) := by ring
      _ = (1 - t) * (X.re - q.re) + t * (Y.re - q.re) := by rw [hab]; ring
  have hAupperOff : (Q - A).re =
      (1 - t) * (Q.re - X.re) + t * (Q.re - Y.re) := by
    rw [Complex.sub_re, hARe]
    calc
      Q.re - ((1 - t) * X.re + t * Y.re) =
          ((1 - t) + t) * Q.re - ((1 - t) * X.re + t * Y.re) := by rw [hab]; ring
      _ = (1 - t) * (Q.re - X.re) + t * (Q.re - Y.re) := by ring
  have hUoff : M * L ≤ (U - q).re := by
    rw [Complex.sub_re, hUre]
    ring_nf
    linarith
  have hqdiffRe : (2 * M + 1) * L < Q.re - q.re := by
    simpa only [Complex.sub_re] using hqdiff
  have hMLmain : M * L ≤ (2 * M + 1) * L := by
    calc
      M * L ≤ M * L + M * L := by linarith [hMLpos]
      _ = 2 * M * L := by ring
      _ ≤ (2 * M + 1) * L := by
        rw [show (2 * M + 1) * L = 2 * M * L + L by ring]
        linarith [hLpos]
  have hMLltQdiff : M * L < Q.re - q.re := hMLmain.trans_lt hqdiffRe
  have hMLleMplus : M * L ≤ (M + 1) * L := by
    rw [show (M + 1) * L = M * L + L by ring]
    linarith [hLpos]
  have hqdiffMinusML : (M + 1) * L < (Q.re - q.re) - M * L := by
    calc
      (M + 1) * L = (2 * M + 1) * L - M * L := by ring
      _ < (Q.re - q.re) - M * L := sub_lt_sub_right hqdiffRe (M * L)
  have hVoff : M * L ≤ (V - q).re := by
    rw [Complex.sub_re, hVre]
    have heq : Q.re - M * L - q.re = (Q.re - q.re) - M * L := by ring
    rw [heq]
    exact (hMLleMplus.trans_lt hqdiffMinusML).le
  have hQoff : M * L ≤ (Q - q).re := by
    exact (hMLltQdiff.le).trans_eq (by rw [Complex.sub_re])
  have hQminusU : M * L ≤ (Q - U).re := by
    rw [Complex.sub_re, hUre]
    have heq : Q.re - (q.re + M * L) = (Q.re - q.re) - M * L := by ring
    rw [heq]
    exact (hMLleMplus.trans_lt hqdiffMinusML).le
  have hQminusV : M * L ≤ (Q - V).re := by
    rw [Complex.sub_re, hVre]
    rw [show Q.re - (Q.re - M * L) = M * L by ring]
  have hleftMargin : 1 / 3 ≤ τ → M * L ≤ (A - q).re := by
    intro hτ13
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · have hτeq : τ = 1 / 3 := by
        have hupper : τ ≤ 1 / 3 := by simpa [one_div] using hfirst
        linarith
      have htOne : t = 1 := by
        dsimp [t]
        rw [if_pos hfirst, hτeq]
        norm_num [smoothStep]
      have hAisU : A = U := by
        rw [hAeq, htOne]
        simp [X, Y, hfirst, U]
      simpa [hAisU] using hUoff
    · by_cases hmid : τ ≤ 2 / 3
      · have hXoff : M * L ≤ X.re - q.re := by
          simpa [X, hfirst, hmid] using hUoff
        have hYoff : M * L ≤ Y.re - q.re := by
          simpa [Y, hfirst, hmid] using hVoff
        rw [hAoff]
        exact additiveB_weighted_ge (sub_nonneg.mpr ht.2) ht.1 hab hXoff hYoff
      · have hXoff : M * L ≤ X.re - q.re := by
          simpa [X, hfirst, hmid] using hVoff
        have hYoff : M * L ≤ Y.re - q.re := by
          simpa [Y, hfirst, hmid] using hQoff
        rw [hAoff]
        exact additiveB_weighted_ge (sub_nonneg.mpr ht.2) ht.1 hab hXoff hYoff
  have hrightMargin : τ ≤ 2 / 3 → M * L ≤ (Q - A).re := by
    intro hτ23
    by_cases hfirst : τ ≤ (3 : ℝ)⁻¹
    · have hXoff : M * L ≤ Q.re - X.re := by
        simpa [X, hfirst] using hQoff
      have hYoff : M * L ≤ Q.re - Y.re := by
        simpa [Y, hfirst] using hQminusU
      rw [hAupperOff]
      exact additiveB_weighted_ge (sub_nonneg.mpr ht.2) ht.1 hab hXoff hYoff
    · have hXoff : M * L ≤ Q.re - X.re := by
        simpa [X, hfirst, hτ23] using hQminusU
      have hYoff : M * L ≤ Q.re - Y.re := by
        simpa [Y, hfirst, hτ23] using hQminusV
      rw [hAupperOff]
      exact additiveB_weighted_ge (sub_nonneg.mpr ht.2) ht.1 hab hXoff hYoff
  have hfirstThird : τ ≤ 1 / 3 →
      (A - q).re = smoothStep (3 * τ) * (M * L) ∧
        ‖A - q‖ ≤ smoothStep (3 * τ) * (M * (L + 2)) := by
    intro hτfirst
    have hfirst : τ ≤ (3 : ℝ)⁻¹ := by simpa [one_div] using hτfirst
    have htFormula : t = smoothStep (3 * τ) := by
      dsimp [t]
      rw [if_pos hfirst]
    have hAform : A = q + (t : ℂ) * S := by
      rw [hAeq]
      simp only [X, Y, if_pos hfirst]
      dsimp [U]
      push_cast
      ring
    have hdiff : A - q = (t : ℂ) * S := by rw [hAform]; ring
    have hreal : (A - q).re = t * (M * L) := by
      rw [hdiff]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hSre]
    have hnorm : ‖A - q‖ ≤ t * (M * (L + 2)) := by
      calc
        ‖A - q‖ = ‖(t : ℂ) * S‖ := by rw [hdiff]
        _ = ‖(t : ℂ)‖ * ‖S‖ := norm_mul _ _
        _ = t * ‖S‖ := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ t * (M * (L + 2)) := mul_le_mul_of_nonneg_left hSbound ht.1
    constructor
    · simpa [L, htFormula] using hreal
    · simpa [L, htFormula] using hnorm
  have hlastThird : 2 / 3 ≤ τ →
      (Q - A).re = (1 - smoothStep (3 * τ - 2)) * (M * L) ∧
        ‖Q - A‖ ≤ (1 - smoothStep (3 * τ - 2)) * (M * (L + 2)) := by
    intro hτlast
    by_cases hmid : τ ≤ 2 / 3
    · have hτeq : τ = 2 / 3 := by linarith
      have hfirst : ¬ τ ≤ (3 : ℝ)⁻¹ := by
        intro h
        have hle : τ ≤ 1 / 3 := by simpa [one_div] using h
        linarith [hτeq]
      have htOne : t = 1 := by
        dsimp [t]
        rw [if_neg hfirst, if_pos hmid, hτeq]
        norm_num [smoothStep]
      have hAisV : A = V := by
        rw [hAeq, htOne]
        simp [X, Y, hfirst, hmid, V]
      have hdiff : Q - A = S := by
        rw [hAisV]
        dsimp [V]
        ring
      have hreal : (Q - A).re = M * L := by rw [hdiff, hSre]
      have hnorm : ‖Q - A‖ ≤ M * (L + 2) := by
        calc
          ‖Q - A‖ = ‖S‖ := by rw [hdiff]
          _ ≤ M * (L + 2) := hSbound
      have hstepzero : smoothStep (3 * τ - 2) = 0 := by
        rw [hτeq]
        norm_num [smoothStep]
      constructor
      · simpa [L, hstepzero] using hreal
      · simpa [L, hstepzero] using hnorm
    · have hfirst : ¬ τ ≤ (3 : ℝ)⁻¹ := by
        intro h
        have hle : τ ≤ 1 / 3 := by simpa [one_div] using h
        linarith [hτlast]
      have htFormula : t = smoothStep (3 * τ - 2) := by
        dsimp [t]
        rw [if_neg hfirst, if_neg hmid]
      have hAform : A = V + (t : ℂ) * S := by
        rw [hAeq]
        simp only [X, Y, if_neg hfirst, if_neg hmid]
        dsimp [V]
        push_cast
        ring
      have hdiff : Q - A = ((1 - t : ℝ) : ℂ) * S := by
        rw [hAform]
        dsimp [V]
        push_cast
        ring
      have hcoef : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hcoefNorm : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t :=
        Complex.norm_of_nonneg hcoef
      have hreal : (Q - A).re = (1 - t) * (M * L) := by
        rw [hdiff]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hSre]
      have hnorm : ‖Q - A‖ ≤ (1 - t) * (M * (L + 2)) := by
        calc
          ‖Q - A‖ = ‖((1 - t : ℝ) : ℂ) * S‖ := by rw [hdiff]
          _ = ‖((1 - t : ℝ) : ℂ)‖ * ‖S‖ := norm_mul _ _
          _ = (1 - t) * ‖S‖ := by rw [hcoefNorm]
          _ ≤ (1 - t) * (M * (L + 2)) := mul_le_mul_of_nonneg_left hSbound hcoef
      constructor
      · simpa [L, htFormula] using hreal
      · simpa [L, htFormula] using hnorm
  have hspeed : ‖additiveBActionPathDeriv M q Q τ‖ ≤
      9 * (‖Q‖ + M * (L + 2)) := by
    have hcoeff_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
        ‖(3 * smoothStepDeriv x : ℂ)‖ ≤ 9 / 2 := by
      have hd := smoothStepDeriv_mem_Icc hx
      have hdnorm : ‖(smoothStepDeriv x : ℂ)‖ = smoothStepDeriv x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
      rw [norm_mul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num, hdnorm]
      linarith only [hd.2]
    have hqquarter : ‖q‖ ≤ ‖Q‖ / 3 := by linarith only [hqQ]
    have hTnonneg : 0 ≤ M * (L + 2) := mul_nonneg hMpos.le (by linarith [hL'])
    have hthird : (1 : ℝ) / 3 = (3 : ℝ)⁻¹ := by norm_num
    by_cases hfirst : τ ≤ 1 / 3
    · have hx : 3 * τ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact mul_nonneg (by norm_num) hτ.1
        · calc 3 * τ ≤ 3 * (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_left hfirst (by norm_num)
            _ = 1 := by norm_num
      have hfirstInv : τ ≤ (3 : ℝ)⁻¹ := by rw [← hthird]; exact hfirst
      have hform : additiveBActionPathDeriv M q Q τ =
          (3 * smoothStepDeriv (3 * τ) : ℂ) * S := by
        simp [additiveBActionPathDeriv, S, hfirstInv]
      have hbound : ‖additiveBActionPathDeriv M q Q τ‖ ≤ (9 / 2) * ‖S‖ := by
        rw [hform, norm_mul]
        exact mul_le_mul_of_nonneg_right (hcoeff_bound hx) (norm_nonneg S)
      calc
        ‖additiveBActionPathDeriv M q Q τ‖ ≤ (9 / 2) * ‖S‖ := hbound
        _ ≤ (9 / 2) * (M * (L + 2)) :=
          mul_le_mul_of_nonneg_left hSbound (by norm_num)
        _ ≤ 9 * (M * (L + 2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hTnonneg
        _ ≤ 9 * (‖Q‖ + M * (L + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Q]) (by norm_num)
    · by_cases hmid : τ ≤ 2 / 3
      · have hτlower : 1 / 3 < τ := lt_of_not_ge hfirst
        have hx : 3 * τ - 1 ∈ Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hτlower, hmid]
        have hfirstInv : ¬ τ ≤ (3 : ℝ)⁻¹ := by
          simpa [hthird] using hfirst
        let D : ℂ := Q - q - 2 * S
        have hform : additiveBActionPathDeriv M q Q τ =
            (3 * smoothStepDeriv (3 * τ - 1) : ℂ) * D := by
          simp [additiveBActionPathDeriv, D, S, hfirstInv, hmid]
        have h2norm : ‖(2 : ℂ) * S‖ = 2 * ‖S‖ := by
          calc
            ‖(2 : ℂ) * S‖ = ‖(2 : ℂ)‖ * ‖S‖ := norm_mul _ _
            _ = 2 * ‖S‖ := by
              rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hDnorm : ‖D‖ ≤ ‖Q‖ + ‖q‖ + 2 * ‖S‖ := by
          dsimp [D]
          calc
            ‖Q - q - 2 * S‖ ≤ ‖Q - q‖ + ‖(2 : ℂ) * S‖ := norm_sub_le _ _
            _ ≤ (‖Q‖ + ‖q‖) + 2 * ‖S‖ :=
              add_le_add (norm_sub_le Q q) (le_of_eq h2norm)
        have hbound : ‖additiveBActionPathDeriv M q Q τ‖ ≤
            (9 / 2) * (‖Q‖ + ‖q‖ + 2 * ‖S‖) := by
          rw [hform, norm_mul]
          exact (mul_le_mul_of_nonneg_right (hcoeff_bound hx) (norm_nonneg D)).trans
            (mul_le_mul_of_nonneg_left hDnorm (by norm_num))
        have hsumBound : ‖Q‖ + ‖q‖ + 2 * ‖S‖ ≤
            (4 / 3) * ‖Q‖ + 2 * (M * (L + 2)) := by
          linarith only [hqquarter, hSbound]
        calc
          ‖additiveBActionPathDeriv M q Q τ‖ ≤
              (9 / 2) * (‖Q‖ + ‖q‖ + 2 * ‖S‖) := hbound
          _ ≤ (9 / 2) * ((4 / 3) * ‖Q‖ + 2 * (M * (L + 2))) :=
            mul_le_mul_of_nonneg_left hsumBound (by norm_num)
          _ ≤ 9 * (‖Q‖ + M * (L + 2)) := by
            calc
              (9 / 2) * ((4 / 3) * ‖Q‖ + 2 * (M * (L + 2))) =
                  6 * ‖Q‖ + 9 * (M * (L + 2)) := by ring
              _ ≤ 9 * ‖Q‖ + 9 * (M * (L + 2)) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg Q)) (le_refl _)
              _ = 9 * (‖Q‖ + M * (L + 2)) := by ring
      · have hτlower : 2 / 3 < τ := lt_of_not_ge hmid
        have hx : 3 * τ - 2 ∈ Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hτlower, hτ.2]
        have hfirstInv : ¬ τ ≤ (3 : ℝ)⁻¹ := by
          simpa [hthird] using hfirst
        have hform : additiveBActionPathDeriv M q Q τ =
            (3 * smoothStepDeriv (3 * τ - 2) : ℂ) * S := by
          simp [additiveBActionPathDeriv, S, hfirstInv, hmid]
        have hbound : ‖additiveBActionPathDeriv M q Q τ‖ ≤ (9 / 2) * ‖S‖ := by
          rw [hform, norm_mul]
          exact mul_le_mul_of_nonneg_right (hcoeff_bound hx) (norm_nonneg S)
        calc
          ‖additiveBActionPathDeriv M q Q τ‖ ≤ (9 / 2) * ‖S‖ := hbound
          _ ≤ (9 / 2) * (M * (L + 2)) :=
            mul_le_mul_of_nonneg_left hSbound (by norm_num)
          _ ≤ 9 * (M * (L + 2)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hTnonneg
          _ ≤ 9 * (‖Q‖ + M * (L + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Q]) (by norm_num)
  exact And.intro (by simpa [A] using hroomA) <|
    And.intro (by simpa [A] using hAlow) <|
    And.intro (by simpa [A] using hAup) <|
    And.intro (by simpa [A] using hArealLow) <|
    And.intro (by simpa [A] using hArealHigh) <|
    And.intro (by simpa [A, L] using hleftMargin) <|
    And.intro (by simpa [A, L] using hrightMargin) <|
    And.intro (by simpa [A, L] using hfirstThird) <|
    And.intro (by simpa [A, L] using hlastThird) (by simpa [L] using hspeed)

end Hilbert16.AdditiveB
