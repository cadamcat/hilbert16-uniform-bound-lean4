import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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

/-- The left edge has zero weight. -/
theorem stripWeight_re_left (κ left amplitude : ℝ) {z : ℂ} (hx : z.re = left) :
    (stripWeight κ left amplitude z).re = 0 := by
  simp [stripWeight_re, hx]

/-- Both horizontal edges have zero weight. -/
theorem stripWeight_re_horizontal (left amplitude : ℝ) {κ : ℝ} {z : ℂ}
    (hy : |κ * z.im| = Real.pi / 2) : (stripWeight κ left amplitude z).re = 0 := by
  rw [stripWeight_re, ← Real.cos_abs (κ * z.im), hy, Real.cos_pi_div_two, mul_zero]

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
