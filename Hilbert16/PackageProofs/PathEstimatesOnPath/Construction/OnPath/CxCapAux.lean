import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapBound
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxFree
/-!
# Auxiliary facts for complex caps

The reciprocal rotating exponential, and the non-cancellation of
`1/X + 1/Y` when `|X|, |Y|` are separated or both `X, Y` lie in the sector
`Re ≥ |·|/2`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- A counter-rotating exponential `c e^(α - i w)`. -/
def vexpn (c α : ℝ) : ℝ → ℂ := fun w => (c : ℂ) * Complex.exp ((α : ℂ) - Complex.I * w)

theorem vexpn_smooth (c α : ℝ) (U : Set ℝ) : VSm (vexpn c α) U := fun n =>
  (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff)))).contDiffOn

theorem iteratedDeriv_vexpn (c α : ℝ) (r : ℕ) :
    iteratedDeriv r (vexpn c α) = fun w => (-Complex.I) ^ r * vexpn c α w := by
  induction r with
  | zero => funext w; simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    have h1 : HasDerivAt (fun w : ℝ => (α : ℂ) - Complex.I * w) (-Complex.I) w := by
      have := ((hasDerivAt_id w).ofReal_comp).const_mul Complex.I
      simpa using this.const_sub (α : ℂ)
    have h2 := (h1.cexp.const_mul (c : ℂ)).const_mul ((-Complex.I) ^ r)
    rw [show (fun w => (-Complex.I) ^ r * vexpn c α w) =
      fun w : ℝ => (-Complex.I) ^ r * ((c : ℂ) * Complex.exp ((α : ℂ) - Complex.I * (w : ℂ))) from rfl,
      h2.deriv]
    simp only [vexpn]; ring

theorem norm_vexpn (c α w : ℝ) : ‖vexpn c α w‖ = |c| * Real.exp α := by
  simp only [vexpn, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp

theorem norm_iteratedDeriv_vexpn (c α : ℝ) (r : ℕ) (w : ℝ) :
    ‖iteratedDeriv r (vexpn c α) w‖ = ‖vexpn c α w‖ := by
  rw [iteratedDeriv_vexpn, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]

theorem inv_vexp {x₀ α : ℝ} (hx : 0 < x₀) (w : ℝ) : (vexp x₀ α w)⁻¹ = vexpn x₀⁻¹ (-α) w := by
  simp only [vexp, vexpn]
  rw [mul_inv, ← Complex.exp_neg]
  push_cast
  ring_nf

theorem half_le_cos {θ : ℝ} (hθ : |θ| ≤ 1) : 1 / 2 ≤ Real.cos θ := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  have : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
  linarith

theorem re_ge_of_im {z : ℂ} (c : ℝ) (hc : 0 < c) (h : |z.im| ≤ 1) :
    ‖(c : ℂ) * Complex.exp z‖ / 2 ≤ ((c : ℂ) * Complex.exp z).re := by
  rw [Complex.re_ofReal_mul, Complex.exp_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_exp]
  have hcos := half_le_cos h
  have hp : 0 ≤ c * Real.exp z.re := (mul_pos hc (Real.exp_pos z.re)).le
  have := mul_le_mul_of_nonneg_left hcos hp
  linarith [show c * (Real.exp z.re * Real.cos z.im) = c * Real.exp z.re * Real.cos z.im by ring]

/-- Non-cancellation of `1/X + 1/Y`. -/
theorem inv_add_norm_ge {X Y : ℂ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (h : ‖Y‖ ≤ ‖X‖ / 2 ∨ 2 * ‖X‖ ≤ ‖Y‖ ∨ (‖X‖ / 2 ≤ X.re ∧ ‖Y‖ / 2 ≤ Y.re)) :
    1 / 3 * (‖X‖⁻¹ + ‖Y‖⁻¹) ≤ ‖X⁻¹ + Y⁻¹‖ := by
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hYn : 0 < ‖Y‖ := norm_pos_iff.2 hY
  rcases h with h | h | ⟨hx, hy⟩
  · have h1 : 2 * ‖X‖⁻¹ ≤ ‖Y‖⁻¹ := by
      rw [← inv_inv (2 : ℝ), ← mul_inv]; exact inv_anti₀ hYn (by linarith)
    have h2 : ‖Y⁻¹‖ - ‖X⁻¹‖ ≤ ‖X⁻¹ + Y⁻¹‖ := by
      have := norm_sub_norm_le (Y⁻¹) (-X⁻¹)
      simp only [sub_neg_eq_add, norm_neg] at this
      rw [add_comm]; exact this
    rw [norm_inv, norm_inv] at h2
    linarith
  · have h1 : 2 * ‖Y‖⁻¹ ≤ ‖X‖⁻¹ := by
      rw [← inv_inv (2 : ℝ), ← mul_inv]; exact inv_anti₀ hXn (by linarith)
    have h2 : ‖X⁻¹‖ - ‖Y⁻¹‖ ≤ ‖X⁻¹ + Y⁻¹‖ := by
      have := norm_sub_norm_le (X⁻¹) (-Y⁻¹)
      simp only [sub_neg_eq_add, norm_neg] at this
      exact this
    rw [norm_inv, norm_inv] at h2
    linarith
  · have hxr : ‖X‖⁻¹ / 2 ≤ (X⁻¹).re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      have e : ‖X‖⁻¹ / 2 = (‖X‖ / 2) / ‖X‖ ^ 2 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right hx (by positivity)
    have hyr : ‖Y‖⁻¹ / 2 ≤ (Y⁻¹).re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      have e : ‖Y‖⁻¹ / 2 = (‖Y‖ / 2) / ‖Y‖ ^ 2 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right hy (by positivity)
    have := Complex.re_le_norm (X⁻¹ + Y⁻¹)
    rw [Complex.add_re] at this
    have h0 : 0 ≤ ‖X‖⁻¹ + ‖Y‖⁻¹ := by positivity
    linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
