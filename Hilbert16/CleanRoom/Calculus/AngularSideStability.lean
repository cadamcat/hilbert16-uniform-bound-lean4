import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.BackgroundSensitivity.ExponentialDifference
/-! # The angular barrier under a finite background perturbation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Hilbert16.PackageProofs.BackgroundSensitivity

private def inverseLogPower (K : ℝ) (z : ℂ) : ℂ := Complex.exp (-(K : ℂ) * Complex.log z)

private theorem inverseLogPower_norm_le_one {K : ℝ} (hK : 0 ≤ K) {z : ℂ}
    (hz : 1 ≤ z.re) : ‖inverseLogPower K z‖ ≤ 1 := by
  have log_nonneg : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (hz.trans (Complex.re_le_norm z))
  rw [inverseLogPower, Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
  simpa only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.log_re, neg_mul] using
    neg_nonpos.mpr (mul_nonneg hK log_nonneg)

private theorem inverseLogPower_difference_le {K : ℝ} (hK : 0 ≤ K) {x y : ℂ}
    (hx : 1 ≤ x.re) (hy : 1 ≤ y.re) :
    ‖inverseLogPower K x - inverseLogPower K y‖ ≤ K * ‖x - y‖ := by
  have derivAt {z : ℂ} (hz : 1 ≤ z.re) :
      HasDerivAt (inverseLogPower K) (inverseLogPower K z * (-(K : ℂ) * z⁻¹)) z :=
    ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le hz)))).const_mul
      (-(K : ℂ))).cexp
  have derivative_le {z : ℂ} (hz : 1 ≤ z.re) :
      ‖inverseLogPower K z * (-(K : ℂ) * z⁻¹)‖ ≤ K := by
    have norm_ge : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have inv_le : ‖z‖⁻¹ ≤ 1 := by
      rw [inv_eq_one_div, div_le_one (zero_lt_one.trans_le norm_ge)]
      exact norm_ge
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg hK, norm_inv]
    calc
      _ ≤ 1 * (K * 1) := mul_le_mul (inverseLogPower_norm_le_one hK hz)
        (mul_le_mul_of_nonneg_left inv_le hK) (by positivity) zero_le_one
      _ = K := by simp
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | 1 ≤ z.re}) (fun z hz => (derivAt hz).hasDerivWithinAt)
    (fun z hz => derivative_le hz) (convex_halfSpace_re_ge 1) hy hx

/-- The polynomial buffer term has Lipschitz bound proportional to the
local scale on a right-half-plane strip. The real power is fixed by the
room. See `02-flags.tex:659–697,745–774`. -/
theorem angularBuffer_difference_le {K M : ℝ} (hK : 0 ≤ K) {x y : ℂ}
    (hx : 1 ≤ x.re) (hy : 1 ≤ y.re) (upper_x : x.re ≤ M) (upper_y : y.re ≤ M) :
    ‖Complex.exp x / Complex.exp ((K : ℂ) * Complex.log x) -
      Complex.exp y / Complex.exp ((K : ℂ) * Complex.log y)‖ ≤
      Real.exp M * (1 + K) * ‖x - y‖ := by
  have product (z : ℂ) : Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z) =
      Complex.exp z * inverseLogPower K z := by
    rw [inverseLogPower, neg_mul, Complex.exp_neg, div_eq_mul_inv]
  rw [product, product]
  have split : Complex.exp x * inverseLogPower K x - Complex.exp y * inverseLogPower K y =
      Complex.exp x * (inverseLogPower K x - inverseLogPower K y) +
        (Complex.exp x - Complex.exp y) * inverseLogPower K y := by ring
  rw [split]
  have first : ‖Complex.exp x * (inverseLogPower K x - inverseLogPower K y)‖ ≤
      Real.exp M * (K * ‖x - y‖) := by
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr upper_x) (inverseLogPower_difference_le hK hx hy)
      (norm_nonneg _) (Real.exp_pos _).le
  have second : ‖(Complex.exp x - Complex.exp y) * inverseLogPower K y‖ ≤ Real.exp M * ‖x - y‖ := by
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul (norm_exp_sub_exp_le_of_re_le upper_x upper_y)
      (inverseLogPower_norm_le_one hK hy) (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add first second).trans_eq (by ring))

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- On a column where the retained logarithms differ by at most `δ`,
the change in the full side barrier is at most that error times the
reference scale, with a constant depending on the room. This compares
the same side parameters at the two determinations. See
`02-flags.tex:659–697,735–774` and `04-calculus.tex:795–812`. -/
theorem angularBarrier_difference_le (reference : BandDetermination P) (actual : BandDetermination Q)
    (band : Fin m) (z : ℂ) {A K M δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (own_ref : 1 ≤ (reference.logarithm band z).re) (own_act : 1 ≤ (actual.logarithm band z).re)
    (upper : ∀ l, band ≤ l → (reference.logarithm l z).re ≤ M ∧ (actual.logarithm l z).re ≤ M)
    (changeLog : ∀ l, band ≤ l → ‖actual.logarithm l z - reference.logarithm l z‖ ≤ δ) :
    ‖actual.barrier band A K z - reference.barrier band A K z‖ ≤
      Real.exp M * (2 + K + |A| * ((Finset.univ.filter (band < ·)).card : ℝ)) * δ := by
  let later := Finset.univ.filter (band < ·)
  let X := fun l => actual.logarithm l z
  let Y := fun l => reference.logarithm l z
  let diff := fun l => Complex.exp (X l) - Complex.exp (Y l)
  let buffer := fun w : ℂ => Complex.exp w / Complex.exp ((K : ℂ) * Complex.log w)
  have scale_le (l : Fin m) (hl : band ≤ l) : ‖diff l‖ ≤ Real.exp M * δ :=
    (norm_exp_sub_exp_le_of_re_le (upper l hl).2 (upper l hl).1).trans
      (mul_le_mul_of_nonneg_left (changeLog l hl) (Real.exp_pos _).le)
  have tail_le : ‖(A : ℂ) * ∑ l ∈ later, diff l‖ ≤ |A| * (later.card * (Real.exp M * δ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ ∑ l ∈ later, ‖diff l‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ later, Real.exp M * δ := by
        exact Finset.sum_le_sum fun l hl => scale_le l (Finset.mem_filter.mp hl).2.le
      _ = _ := by simp [nsmul_eq_mul]
  have buffer_le : ‖buffer (X band) - buffer (Y band)‖ ≤ Real.exp M * (1 + K) * δ :=
    (angularBuffer_difference_le hK own_act own_ref (upper band le_rfl).2 (upper band le_rfl).1).trans
      (mul_le_mul_of_nonneg_left (changeLog band le_rfl) (by positivity))
  have split : actual.barrier band A K z - reference.barrier band A K z =
      diff band - (A : ℂ) * (∑ l ∈ later, diff l) - (buffer (X band) - buffer (Y band)) := by
    dsimp [BandDetermination.barrier, BandDetermination.scale, diff, X, Y, buffer, later]
    rw [Finset.sum_sub_distrib]
    ring
  rw [split]
  calc
    _ ≤ Real.exp M * δ + |A| * (later.card * (Real.exp M * δ)) + Real.exp M * (1 + K) * δ :=
      (norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (scale_le band le_rfl) tail_le)) buffer_le)
    _ = _ := by dsimp only [later]; ring

/-- A remaining reference margin transfers once its size pays the
barrier change at that column. See `02-flags.tex:692–697,745–774`. -/
theorem angularBarrier_nonneg_of_margin (reference : BandDetermination P) (actual : BandDetermination Q)
    (band : Fin m) (z : ℂ) {A K δ : ℝ}
    (close : ‖actual.barrier band A K z - reference.barrier band A K z‖ ≤ δ)
    (margin : δ ≤ (reference.barrier band A K z).re) : 0 ≤ (actual.barrier band A K z).re := by
  have h := (Complex.abs_re_le_norm _).trans close
  rw [Complex.sub_re] at h
  linarith [(abs_le.mp h).1]

/-- A logarithm perturbation paid by half the good-contour margin leaves
the actual cosine positive on the reference contour. See
`02-flags.tex:581–592,745–774`. -/
theorem angularGoodCosine_ge_of_log_close {reference actual : ℂ} {ε speed : ℝ}
    (good : Real.cos reference.im = ε / speed)
    (close : ‖actual - reference‖ ≤ (ε / 2) / speed) :
    (ε / 2) / speed ≤ Real.cos actual.im := by
  have phase : |actual.im - reference.im| ≤ ‖actual - reference‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have cosine := (Real.abs_cos_sub_cos_le actual.im reference.im).trans (phase.trans close)
  have half : (ε / 2) / speed = (ε / speed) / 2 := by
    simp only [div_eq_mul_inv]
    ring
  rw [good, half] at cosine
  rw [half]
  linarith [(abs_le.mp cosine).1]

#print axioms angularBuffer_difference_le
#print axioms angularBarrier_difference_le
#print axioms angularBarrier_nonneg_of_margin
#print axioms angularGoodCosine_ge_of_log_close

end Hilbert16.CleanRoom
