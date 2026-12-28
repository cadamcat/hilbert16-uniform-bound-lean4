import Hilbert16.Blueprint.Dynamics
import Hilbert16.CleanRoom.Calculus.ScheduledSideMaximum
/-! # A harmonic majorant for the power term of the side

The real part of the scale divided by its logarithm is positive
on the late right half-plane. It pays the power term at every
permitted side power, while its cost on the good collar is smaller
than any fixed fraction of the join cost.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem scaleArgument (S : ℂ) (pos : 0 < S.re) :
    |S.arg| ≤ 2 ∧ S.im * S.arg = |S.im| * |S.arg| ∧ |S.im| ≤ ‖S‖ * |S.arg| := by
  have limit := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl pos)
  refine ⟨by linarith [Real.pi_lt_four], ?_, ?_⟩
  · rcases le_or_gt 0 S.arg with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mp h)]
    · rw [abs_of_neg h, abs_of_neg (Complex.arg_neg_iff.mp h), neg_mul_neg]
  · have eq := congrArg (fun x : ℝ => |x|) (Complex.norm_mul_sin_arg S)
    rw [← show |‖S‖ * Real.sin S.arg| = |S.im| from eq, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (norm_nonneg _)

theorem sideGaugeBounds (S : ℂ) (pos : 0 < S.re) (high : 2 ≤ (Complex.log S).re) :
    ‖S‖ / (2 * (Complex.log S).re ^ 2) ≤ (S / Complex.log S).re ∧
    (S / Complex.log S).re ≤ (S.re * (Complex.log S).re + 2 * ‖S‖) / (Complex.log S).re ^ 2 := by
  obtain ⟨angle, prod, sin⟩ := scaleArgument S pos
  let x := (Complex.log S).re
  have x0 : 0 < x := by unfold x; linarith
  have S0 := pos.trans_le (Complex.re_le_norm S)
  have size := Complex.sq_norm S
  rw [Complex.normSq_apply] at size
  have low : ‖S‖ ≤ S.re * x + S.im * S.arg := by
    apply (mul_le_mul_iff_right₀ S0).mp
    have real := mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm S).trans (le_mul_of_one_le_right S0.le (by unfold x; linarith : 1 ≤ x))) pos.le
    have imag := mul_le_mul_of_nonneg_left sin (abs_nonneg S.im)
    rw [← sq, sq_abs] at imag
    rw [prod]
    nlinarith
  have up : S.im * S.arg ≤ 2 * ‖S‖ := by
    rw [prod, mul_comm 2]
    exact mul_le_mul (Complex.abs_im_le_norm _) angle (abs_nonneg _) S0.le
  have square := sq_nonneg S.arg
  have smax : S.arg ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (angle.trans high) _
  rw [Complex.div_re, Complex.normSq_apply, Complex.log_im, ← add_div]
  have dom : 0 < x * x + S.arg * S.arg := by nlinarith
  constructor
  · refine (div_le_div_of_nonneg_left (norm_nonneg _) dom
      (show x * x + S.arg * S.arg ≤ 2 * x ^ 2 by nlinarith)).trans
        ((div_le_div_iff_of_pos_right dom).mpr low)
  exact (div_le_div_of_nonneg_left (S0.le.trans low) (sq_pos_of_pos x0)
    (show x ^ 2 ≤ x * x + S.arg * S.arg by nlinarith)).trans
      ((div_le_div_iff_of_pos_right (sq_pos_of_pos x0)).mpr (add_le_add le_rfl up))

theorem sideGauge_positive (S : ℂ) (pos : 0 < S.re) (high : 2 ≤ (Complex.log S).re) :
    0 ≤ (S / Complex.log S).re :=
  (div_nonneg (norm_nonneg S) (by positivity)).trans (sideGaugeBounds S pos high).1

#print axioms sideGaugeBounds

end Hilbert16.CleanRoom.Route
