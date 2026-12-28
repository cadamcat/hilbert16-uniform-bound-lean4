import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
/-!
Positive harmonic weights on rectangles, realized as real parts of entire
hyperbolic sine functions. These weights vanish on the left and horizontal
edges and give the transition propagation weight of 03-separation.tex:1009–1065.
Holomorphic pullback requires no injectivity of the coordinate function.
-/

open Set Complex
open scoped Topology

namespace Hilbert16.Separation

/-- The holomorphic function whose real part is the rectangle propagation weight.
The left coordinate is `left`; the horizontal edges have `κ * |Im z| = π / 2`. -/
noncomputable def stripWeight (κ left amplitude : ℝ) (z : ℂ) : ℂ :=
  (amplitude : ℂ) * Complex.sinh ((κ : ℂ) * (z - left))

/-- The rectangle weight is entire. -/
theorem analyticAt_stripWeight (κ left amplitude : ℝ) (z : ℂ) :
    AnalyticAt ℂ (stripWeight κ left amplitude) z := by
  unfold stripWeight
  fun_prop

/-- The real rectangle weight is harmonic after any holomorphic pullback. -/
theorem harmonicOnNhd_stripWeight_comp (κ left amplitude : ℝ)
    {φ : ℂ → ℂ} {U : Set ℂ} (hφ : AnalyticOnNhd ℂ φ U) :
    InnerProductSpace.HarmonicOnNhd (fun z => (stripWeight κ left amplitude (φ z)).re) U := by
  intro z hz
  exact ((analyticAt_stripWeight κ left amplitude (φ z)).comp (hφ z hz)).harmonicAt_re

/-- The real part has the explicit hyperbolic-sine/cosine form. -/
theorem stripWeight_re (κ left amplitude : ℝ) (z : ℂ) :
    (stripWeight κ left amplitude z).re =
      amplitude * Real.sinh (κ * (z.re - left)) * Real.cos (κ * z.im) := by
  have hsinh (v : ℂ) : (Complex.sinh v).re = Real.sinh v.re * Real.cos v.im := by
    rw [Complex.sinh, Complex.div_ofNat_re]
    simp only [Complex.sub_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Real.cos_neg, Real.sinh_eq]
    ring
  simp only [stripWeight, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, hsinh, Complex.sub_re,
    Complex.sub_im, mul_assoc]

/-- The weight is nonnegative on the closed right half-strip. -/
theorem stripWeight_re_nonneg {κ left amplitude : ℝ} {z : ℂ}
    (hκ : 0 ≤ κ) (hA : 0 ≤ amplitude) (hx : left ≤ z.re)
    (hy : |κ * z.im| ≤ Real.pi / 2) : 0 ≤ (stripWeight κ left amplitude z).re := by
  rw [stripWeight_re]
  exact mul_nonneg (mul_nonneg hA (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ (sub_nonneg.mpr hx))))
    (Real.cos_nonneg_of_mem_Icc (abs_le.mp hy))

/-- The weight is positive inside the right half-strip when its amplitude is positive. -/
theorem stripWeight_re_pos {κ left amplitude : ℝ} {z : ℂ}
    (hκ : 0 < κ) (hA : 0 < amplitude) (hx : left < z.re)
    (hy : |κ * z.im| < Real.pi / 2) : 0 < (stripWeight κ left amplitude z).re := by
  rw [stripWeight_re]
  exact mul_pos (mul_pos hA (Real.sinh_pos_iff.mpr (mul_pos hκ (sub_pos.mpr hx))))
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hy))

/-- The left edge has zero weight. -/
theorem stripWeight_re_left (κ left amplitude : ℝ) {z : ℂ} (hx : z.re = left) :
    (stripWeight κ left amplitude z).re = 0 := by
  simp [stripWeight_re, hx]

/-- Both horizontal edges have zero weight. -/
theorem stripWeight_re_horizontal (left amplitude : ℝ) {κ : ℝ} {z : ℂ}
    (hy : |κ * z.im| = Real.pi / 2) : (stripWeight κ left amplitude z).re = 0 := by
  rw [stripWeight_re, ← Real.cos_abs (κ * z.im), hy, Real.cos_pi_div_two, mul_zero]

/-- Away from the horizontal edges, the weight one unit to the right of the
left edge has a fixed positive fraction of the amplitude. -/
theorem stripWeight_re_target_lower {κ left amplitude θ : ℝ} {z : ℂ}
    (hκ : 0 < κ) (hA : 0 ≤ amplitude) (hθ : θ < Real.pi / 2)
    (hx : z.re = left + 1) (hy : |κ * z.im| ≤ θ) :
    amplitude * Real.sinh κ * Real.cos θ ≤ (stripWeight κ left amplitude z).re ∧
      0 < Real.sinh κ * Real.cos θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hy
  have hcos : Real.cos θ ≤ Real.cos (κ * z.im) := by
    rw [← Real.cos_abs (κ * z.im)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hy
  constructor
  · rw [stripWeight_re, hx]
    simp only [add_sub_cancel_left, mul_one]
    exact mul_le_mul_of_nonneg_left hcos
      (mul_nonneg hA (Real.sinh_nonneg_iff.mpr hκ.le))
  · exact mul_pos (Real.sinh_pos_iff.mpr hκ)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩)

/-- The weight grows no faster than half its amplitude times an exponential.
This is the upper bound used to compare it with the source costs. -/
theorem stripWeight_re_le_exp {κ left amplitude : ℝ} {z : ℂ}
    (hκ : 0 ≤ κ) (hA : 0 ≤ amplitude) (hx : left ≤ z.re) :
    (stripWeight κ left amplitude z).re ≤
      amplitude / 2 * Real.exp (κ * (z.re - left)) := by
  have hs : 0 ≤ Real.sinh (κ * (z.re - left)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hκ (sub_nonneg.mpr hx))
  have hse : Real.sinh (κ * (z.re - left)) ≤ Real.exp (κ * (z.re - left)) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(κ * (z.re - left)))]
  rw [stripWeight_re]
  calc
    amplitude * Real.sinh (κ * (z.re - left)) * Real.cos (κ * z.im) ≤
        amplitude * Real.sinh (κ * (z.re - left)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg hA hs)
    _ ≤ amplitude * (Real.exp (κ * (z.re - left)) / 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hse hA
    _ = amplitude / 2 * Real.exp (κ * (z.re - left)) := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.analyticAt_stripWeight
#print axioms Hilbert16.Separation.harmonicOnNhd_stripWeight_comp
#print axioms Hilbert16.Separation.stripWeight_re
#print axioms Hilbert16.Separation.stripWeight_re_nonneg
#print axioms Hilbert16.Separation.stripWeight_re_pos
#print axioms Hilbert16.Separation.stripWeight_re_left
#print axioms Hilbert16.Separation.stripWeight_re_horizontal
#print axioms Hilbert16.Separation.stripWeight_re_target_lower
#print axioms Hilbert16.Separation.stripWeight_re_le_exp
