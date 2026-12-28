import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Hilbert16.FlagContours.Trig
/-! # The real polynomial correction as the side power decreases -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours

open Set

private theorem margin_real_antitone_of_im_nonneg {z : ℂ}
    (real : 10 ≤ z.re) (logLarge : Real.exp 6 ≤ z.re) (im : 0 ≤ z.im) (phase : z.im ≤ Real.pi / 2) :
    AntitoneOn (fun K : ℝ => (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re) (Icc 2 4) := by
  let a := Complex.arg z
  let l := Real.log ‖z‖
  have realPos : 0 < z.re := by linarith
  have normLower : z.re ≤ ‖z‖ := le_abs_self _ |>.trans (Complex.abs_re_le_norm z)
  have normPos := realPos.trans_le normLower
  have ne : z ≠ 0 := norm_pos_iff.mp normPos
  have logLower : 6 ≤ l := (Real.le_log_iff_exp_le normPos).mpr (logLarge.trans normLower)
  have argNonnegative : 0 ≤ a := Complex.arg_nonneg_iff.mpr im
  have argUpper : a ≤ 3 / z.re := by
    have raw := (arg_bounds realPos im).2
    rw [Complex.re_add_im] at raw
    calc
      _ ≤ Real.pi / 2 * (z.im / ‖z‖) := raw
      _ ≤ Real.pi / 2 * (Real.pi / 2 / z.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_of_nonneg_right phase normPos.le).trans
          (div_le_div_of_nonneg_left (by positivity) realPos normLower)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ realPos.le
        nlinarith [Real.pi_pos, Real.pi_lt_d2]
  let f := fun K : ℝ => Real.exp (-(K * l)) * Real.cos (z.im - K * a)
  have df (K : ℝ) : HasDerivAt f
      (Real.exp (-(K * l)) * (a * Real.sin (z.im - K * a) - l * Real.cos (z.im - K * a))) K := by
    have amplitude := ((hasDerivAt_id K).mul_const l).neg.exp
    have angle := ((hasDerivAt_const K z.im).sub ((hasDerivAt_id K).mul_const a)).cos
    convert amplitude.mul angle using 1 <;> first | rfl | (dsimp [id]; ring)
  have anti : AntitoneOn f (Icc 2 4) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 2 4)
      (fun K _ => (df K).continuousAt.continuousWithinAt)
      (fun K _ => (df K).differentiableAt.differentiableWithinAt)
    intro K near
    have Kbounds : K ∈ Icc (2 : ℝ) 4 := interior_subset near
    have cosLower := margin_cos_lower real im phase (by linarith [Kbounds.1]) Kbounds.2 Kbounds.1
    rw [Complex.re_add_im] at cosLower
    have nonpositive : a * Real.sin (z.im - K * a) ≤ l * Real.cos (z.im - K * a) := by
      calc
        _ ≤ a := mul_le_of_le_one_right argNonnegative (Real.sin_le_one _)
        _ ≤ 3 / z.re := argUpper
        _ = 6 * (1 / (2 * z.re)) := by ring
        _ ≤ _ := mul_le_mul logLower cosLower (by positivity) (by linarith)
    rw [(df K).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr nonpositive)
  intro K origin L chosen ordered
  have expression (p : ℝ) : (Complex.exp z / Complex.exp ((p : ℂ) * Complex.log z)).re = Real.exp z.re * f p := by
    rw [re_exp_div_cpowK z p ne, Real.rpow_def_of_pos normPos]
    dsimp [f, a, l]
    rw [mul_neg, mul_comm (Real.log ‖z‖) p]
    ring
  change (Complex.exp z / Complex.exp ((L : ℂ) * Complex.log z)).re ≤
    (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re
  rw [expression K, expression L]
  exact mul_le_mul_of_nonneg_left (anti origin chosen ordered) (Real.exp_pos _).le

/-- At sufficiently large real logarithms and within either signed
owning phase, decreasing the power increases the real correction
subtracted in the side barrier.
Source: 02-flags.tex:602–630; 03-separation.tex:43–54. -/
theorem sideCorrection_antitone {z : ℂ}
    (real : 10 ≤ z.re) (logLarge : Real.exp 6 ≤ z.re) (phase : |z.im| ≤ Real.pi / 2) :
    AntitoneOn (fun K : ℝ => (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re) (Icc 2 4) := by
  rcases le_or_gt 0 z.im with nonnegative | negative
  · exact margin_real_antitone_of_im_nonneg real logLarge nonnegative ((abs_of_nonneg nonnegative) ▸ phase)
  let w : ℂ := (z.re : ℂ) + (-z.im : ℝ) * Complex.I
  have realPart : w.re = z.re := by simp [w]
  have imaginary : w.im = -z.im := by simp [w]
  have anti := margin_real_antitone_of_im_nonneg (z := w) (realPart.symm ▸ real) (realPart.symm ▸ logLarge)
    (imaginary.symm ▸ neg_nonneg.mpr negative.le) (imaginary.symm ▸ ((abs_of_neg negative) ▸ phase))
  have flip : z = (z.re : ℂ) + (-(-z.im) : ℝ) * Complex.I := by rw [neg_neg, Complex.re_add_im]
  have copy (K : ℝ) : (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re =
      (Complex.exp w / Complex.exp ((K : ℂ) * Complex.log w)).re := by
    have h := margin_re_neg (ρ := z.re) (t := -z.im) (K := K) (by linarith)
    rw [← flip] at h
    exact h
  intro K origin L chosen ordered
  change (Complex.exp z / Complex.exp ((L : ℂ) * Complex.log z)).re ≤
    (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re
  rw [copy K, copy L]
  exact anti origin chosen ordered

#print axioms sideCorrection_antitone

end Hilbert16.FlagContours
