import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-!
# Hyperbolic tangents on horizontal strips

On the strip `|Im ζ| < π/2` the hyperbolic cosine has no zeros, so `tanh` is
holomorphic there. On `|Im ζ| ≤ π/4` both `tanh` and `1 - tanh²` are bounded,
and `1 - tanh² ζ` decays with `|Re ζ|`.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real

theorem normSq_cosh (ζ : ℂ) :
    normSq (cosh ζ) = Real.sinh ζ.re ^ 2 + Real.cos ζ.im ^ 2 := by
  have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * I := (re_add_im ζ).symm
  have h : cosh ζ = ((Real.cosh ζ.re * Real.cos ζ.im : ℝ) : ℂ) +
      ((Real.sinh ζ.re * Real.sin ζ.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [hζ]
    rw [Complex.cosh_add, cosh_mul_I, sinh_mul_I]
    push_cast
    ring
  rw [h, normSq_add_mul_I]
  have h1 := Real.cosh_sq ζ.re
  have h2 := Real.sin_sq_add_cos_sq ζ.im
  nlinarith [h1, h2]

theorem normSq_sinh (ζ : ℂ) :
    normSq (sinh ζ) = Real.sinh ζ.re ^ 2 + Real.sin ζ.im ^ 2 := by
  have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * I := (re_add_im ζ).symm
  have h : sinh ζ = ((Real.sinh ζ.re * Real.cos ζ.im : ℝ) : ℂ) +
      ((Real.cosh ζ.re * Real.sin ζ.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [hζ]
    rw [Complex.sinh_add, cosh_mul_I, sinh_mul_I]
    push_cast
    ring
  rw [h, normSq_add_mul_I]
  have h1 := Real.cosh_sq ζ.re
  have h2 := Real.sin_sq_add_cos_sq ζ.im
  nlinarith [h1, h2]

theorem cos_im_pos {ζ : ℂ} (h : |ζ.im| < π / 2) : 0 < Real.cos ζ.im :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le ζ.im], by linarith [le_abs_self ζ.im]⟩

theorem cosh_ne_zero_of_im {ζ : ℂ} (h : |ζ.im| < π / 2) : cosh ζ ≠ 0 := by
  intro h0
  have := normSq_cosh ζ
  rw [h0, map_zero] at this
  have hc := cos_im_pos h
  nlinarith [sq_nonneg (Real.sinh ζ.re)]

theorem analyticAt_tanh {ζ : ℂ} (h : |ζ.im| < π / 2) : AnalyticAt ℂ tanh ζ := by
  have : tanh = fun z => sinh z / cosh z := funext fun z => tanh_eq_sinh_div_cosh z
  rw [this]
  exact Complex.analyticAt_sinh.div Complex.analyticAt_cosh (cosh_ne_zero_of_im h)

theorem cos_sq_ge_half {y : ℝ} (h : |y| ≤ π / 4) : 1 / 2 ≤ Real.cos y ^ 2 := by
  have h2 : 0 ≤ Real.cos (2 * y) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  rw [Real.cos_two_mul] at h2
  linarith

theorem one_sub_tanh_sq {ζ : ℂ} (h : cosh ζ ≠ 0) : 1 - tanh ζ ^ 2 = 1 / cosh ζ ^ 2 := by
  rw [tanh_eq_sinh_div_cosh]
  have := cosh_sq_sub_sinh_sq ζ
  field_simp
  linear_combination this

theorem norm_one_sub_tanh_sq {ζ : ℂ} (h : |ζ.im| < π / 2) :
    ‖1 - tanh ζ ^ 2‖ = 1 / (Real.sinh ζ.re ^ 2 + Real.cos ζ.im ^ 2) := by
  rw [one_sub_tanh_sq (cosh_ne_zero_of_im h), norm_div, norm_one, norm_pow,
    ← normSq_cosh, ← Complex.normSq_eq_norm_sq]

theorem norm_one_sub_tanh_sq_le_two {ζ : ℂ} (h : |ζ.im| ≤ π / 4) : ‖1 - tanh ζ ^ 2‖ ≤ 2 := by
  have h' : |ζ.im| < π / 2 := by linarith [Real.pi_pos]
  rw [norm_one_sub_tanh_sq h']
  have := cos_sq_ge_half h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sinh ζ.re)]

theorem norm_one_sub_tanh_sq_le_sinh {ζ : ℂ} (h : |ζ.im| < π / 2) (hre : ζ.re ≠ 0) :
    ‖1 - tanh ζ ^ 2‖ ≤ 1 / Real.sinh ζ.re ^ 2 := by
  rw [norm_one_sub_tanh_sq h]
  have hs : 0 < Real.sinh ζ.re ^ 2 := by
    have : Real.sinh ζ.re ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
    positivity
  apply one_div_le_one_div_of_le hs
  nlinarith [sq_nonneg (Real.cos ζ.im)]

theorem norm_tanh_le_one {ζ : ℂ} (h : |ζ.im| ≤ π / 4) : ‖tanh ζ‖ ≤ 1 := by
  have h' : |ζ.im| < π / 2 := by linarith [Real.pi_pos]
  rw [tanh_eq_sinh_div_cosh, norm_div]
  have hc : 0 < ‖cosh ζ‖ := norm_pos_iff.mpr (cosh_ne_zero_of_im h')
  rw [div_le_one hc]
  have h1 : ‖sinh ζ‖ ^ 2 ≤ ‖cosh ζ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_sinh, normSq_cosh]
    have := cos_sq_ge_half h
    have := Real.sin_sq_add_cos_sq ζ.im
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1

end Hilbert16.ImplicitRoots
