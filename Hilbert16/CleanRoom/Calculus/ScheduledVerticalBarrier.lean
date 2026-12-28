import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Growth on a single lateral band with two vertical ends

After subtracting the middle phase of one lateral band the imaginary
part is bounded by `5π/18`. An increasing exponential of slope `6/5`
therefore retains a positive real part, as does a decreasing one
of slope `−1`. The two terms pay the end bounds independently.
Source: `03-separation.tex:435–499,1168–1209`,
`04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set

def verticalBarrier (a k : ℝ) (z : ℂ) : ℂ := Complex.exp (a + k * z)

theorem verticalBarrier_lower {z : ℂ} (angle : |z.im| ≤ 5 * Real.pi / 18)
    (a k : ℝ) (slope : |k| ≤ 6 / 5) :
    Real.exp (a + k * z.re) / 2 ≤ (verticalBarrier a k z).re := by
  have bound : |k * z.im| ≤ Real.pi / 3 := by
    rw [abs_mul]
    exact (mul_le_mul slope angle (abs_nonneg _) (by norm_num)).trans (by linarith)
  have cosine : 1 / 2 ≤ Real.cos (k * z.im) := by
    rw [← Real.cos_abs (k * z.im), ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) bound
  simp only [verticalBarrier, Complex.exp_re, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, zero_add]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left cosine (Real.exp_pos (a + k * z.re)).le

theorem verticalBarrier_upper {z : ℂ} {a k : ℝ} (small : a + k * z.re ≤ 0) :
    (verticalBarrier a k z).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ?_
  simp only [verticalBarrier, Complex.norm_exp, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Real.exp_le_one_iff.mpr small

theorem verticalBarrier_regular {U : Set ℂ} {L : ℂ → ℂ} (h : DiffContOnCl ℂ L U) (a k : ℝ) :
    DiffContOnCl ℂ (fun z => verticalBarrier a k (L z)) U :=
  Complex.differentiable_exp.comp_diffContOnCl (diffContOnCl_const.add (h.const_smul (k : ℂ)))

theorem verticalMaximum {U : Set ℂ} {h L : ℂ → ℂ}
    (bounded : Bornology.IsBounded U) (hol : DiffContOnCl ℂ h U) (coord : DiffContOnCl ℂ L U)
    {M a b : ℝ} (pos : 0 < M)
    (angle : ∀ w ∈ closure U, |(L w).im| ≤ 5 * Real.pi / 18)
    (front : ∀ w ∈ frontier U, ‖h w‖ ≤ M ∨
      ‖h w‖ ≤ M * Real.exp (Real.exp (a + -1 * (L w).re) / 2) ∨
      ‖h w‖ ≤ M * Real.exp (Real.exp (b + 6 / 5 * (L w).re) / 2))
    {z : ℂ} (inside : z ∈ U) (left : a + -1 * (L z).re ≤ 0)
    (right : b + 6 / 5 * (L z).re ≤ 0) :
    ‖h z‖ ≤ M * Real.exp 2 := by
  let Φ (w : ℂ) := verticalBarrier a (-1) (L w) + verticalBarrier b (6 / 5) (L w)
  let W (w : ℂ) := Complex.exp (-Φ w) * h w
  have reg : DiffContOnCl ℂ Φ U :=
    (verticalBarrier_regular coord _ _).add (verticalBarrier_regular coord _ _)
  have weighted : DiffContOnCl ℂ W U := (Complex.differentiable_exp.comp_diffContOnCl reg.neg).smul hol
  have compare (w : ℂ) : ‖W w‖ ≤ M ↔ ‖h w‖ ≤ M * Real.exp (Φ w).re := by
    rw [show W w = _ * h w from rfl, norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm M]
  have estimate : ‖W z‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le bounded weighted _ (subset_closure inside)
    intro w hw
    rw [compare]
    have ang := angle w (frontier_subset_closure hw)
    have low := verticalBarrier_lower ang a (-1) (by norm_num)
    have high := verticalBarrier_lower ang b (6 / 5) (by norm_num)
    have low0 := (half_pos (Real.exp_pos _)).le.trans low
    have high0 := (half_pos (Real.exp_pos _)).le.trans high
    rw [show (Φ w).re = _ + _ from Complex.add_re _ _]
    rcases front w hw with lateral | earlier | later
    · exact lateral.trans (le_mul_of_one_le_right pos.le (Real.one_le_exp (add_nonneg low0 high0)))
    · exact earlier.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (low.trans (le_add_of_nonneg_right high0))) pos.le)
    · exact later.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (high.trans (le_add_of_nonneg_left low0))) pos.le)
  refine ((compare z).mp estimate).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) pos.le)
  unfold Φ
  rw [Complex.add_re]
  linarith [verticalBarrier_upper left, verticalBarrier_upper right]

#print axioms verticalMaximum

end Hilbert16.CleanRoom.Route
