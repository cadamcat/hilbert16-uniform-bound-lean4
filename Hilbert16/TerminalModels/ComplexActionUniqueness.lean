import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Uniqueness of the bounded-action branch on a complex half-plane -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

theorem complex_log_halfPlane_bound (x y : ℂ)
    (hx : (1 / 2 : ℝ) < x.re) (hy : (1 / 2 : ℝ) < y.re) :
    ‖Complex.log y - Complex.log x‖ ≤ 2 * ‖y - x‖ := by
  let U : Set ℂ := {z | (1 / 2 : ℝ) < z.re}
  have hslit (z : ℂ) (hz : z ∈ U) : z ∈ Complex.slitPlane :=
    Or.inl (lt_trans (by norm_num) hz)
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => Complex.differentiableAt_log (hslit z hz))
    (s := U) (C := 2) ?_ (convex_halfSpace_re_gt (1 / 2)) hx hy
  intro z hz
  rw [Complex.deriv_log (hslit z hz), norm_inv]
  have hnorm : (1 / 2 : ℝ) ≤ ‖z‖ := hz.le.trans (Complex.re_le_norm z)
  simpa using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hnorm)

def complexLogAction (delta y : ℂ) : ℂ := y + delta * Complex.log y

/-- The holomorphic action has at most one root in the full right half-plane,
uniformly in the small complex correction parameter.
Source: 10-terminal.tex:333–347. -/
theorem complexLogAction_injective (delta : ℂ) (hd : ‖delta‖ < 1 / 4) :
    Set.InjOn (complexLogAction delta) {y | (1 / 2 : ℝ) < y.re} := by
  intro x hx y hy heq
  have hdiff : y - x = delta * (Complex.log x - Complex.log y) := by
    dsimp only [complexLogAction] at heq
    linear_combination -heq
  have hb := complex_log_halfPlane_bound y x hy hx
  have hnorm : ‖y - x‖ ≤ (2 * ‖delta‖) * ‖y - x‖ := by
    calc
      ‖y - x‖ = ‖delta‖ * ‖Complex.log x - Complex.log y‖ := by rw [hdiff, norm_mul]
      _ ≤ ‖delta‖ * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg delta)
      _ = (2 * ‖delta‖) * ‖y - x‖ := by rw [norm_sub_rev x y]; ring
  have hz : ‖y - x‖ = 0 := by
    nlinarith only [hnorm, hd, norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem complexLogAction_derivative_unit (delta y : ℂ)
    (hd : ‖delta‖ < 1 / 4) (hy : (1 / 2 : ℝ) < y.re) :
    1 + delta * y⁻¹ ≠ 0 := by
  have hnorm : (1 / 2 : ℝ) < ‖y‖ := hy.trans_le (Complex.re_le_norm y)
  have hyne : y ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hnorm)
  intro hzero
  have hdy : delta = -y := by
    have h := congrArg (fun z : ℂ => z * y) hzero
    field_simp [hyne] at h
    linear_combination h
  rw [hdy, norm_neg] at hd
  linarith only [hd, hnorm]

theorem complexLogAction_real (delta y : ℝ) (hy : 0 < y) :
    complexLogAction (delta : ℂ) (y : ℂ) = (y + delta * Real.log y : ℝ) := by
  simp only [complexLogAction, ← Complex.ofReal_log hy.le, Complex.ofReal_add,
    Complex.ofReal_mul]

#print axioms complexLogAction_injective
#print axioms complexLogAction_derivative_unit

end Hilbert16.TerminalModels
