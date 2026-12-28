import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
/-! # Derivatives of Gaussian interpolants on the unit strip -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/-- For `y ≥ 0`, `2 y e^{-y²} ≤ 1`, since `2 y ≤ 1 + y² ≤ e^{y²}`. -/
private theorem expInterpolantDeriv_two_mul_exp_le (y : ℝ) :
    2 * y * Real.exp (-y ^ 2) ≤ 1 := by
  have h1 : 2 * y ≤ Real.exp (y ^ 2) := by
    have := Real.add_one_le_exp (y ^ 2)
    nlinarith [sq_nonneg (y - 1)]
  have h2 : Real.exp (-y ^ 2) * Real.exp (y ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 ≤ Real.exp (-y ^ 2) := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right h1 h3]

/-- On the strip `|Im z| < 1` the Gaussian `exp (-(δ (z - a))²)` is bounded in norm by
`e^{D₀²} e^{-(δ (Re z - a))²}`, because the real part of `-(δ (z - a))²` equals
`-(δ (Re z - a))² + δ² (Im z)²`. -/
private theorem expInterpolantDeriv_gauss_norm_le (z : ℂ) (a δ D₀ : ℝ) (hδ : 0 ≤ δ)
    (hδD : δ ≤ D₀) (hz : |z.im| < 1) :
    ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖ ≤
      Real.exp (D₀ ^ 2) * Real.exp (-(δ * (z.re - a)) ^ 2) := by
  have hre : (-((δ : ℂ) * (z - a)) ^ 2).re = -(δ * (z.re - a)) ^ 2 + δ ^ 2 * z.im ^ 2 := by
    simp only [Complex.neg_re, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsq : z.im ^ 2 ≤ 1 := by
    have h := abs_lt.mp hz
    nlinarith [h.1, h.2]
  have hδ2 : δ ^ 2 ≤ D₀ ^ 2 := by nlinarith
  have hB : δ ^ 2 * z.im ^ 2 ≤ D₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg δ)
    linarith
  calc ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖
      = Real.exp (-(δ * (z.re - a)) ^ 2) * Real.exp (δ ^ 2 * z.im ^ 2) := by
        rw [Complex.norm_exp, hre, Real.exp_add]
    _ ≤ Real.exp (-(δ * (z.re - a)) ^ 2) * Real.exp (D₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le
    _ = Real.exp (D₀ ^ 2) * Real.exp (-(δ * (z.re - a)) ^ 2) := mul_comm _ _

/-- On `|Im z| < 1` the factor `-2 δ² (z - a)` has norm at most `2 δ² (|Re z - a| + 1)`. -/
private theorem expInterpolantDeriv_factor_norm (z : ℂ) (a δ : ℝ) (hδ : 0 ≤ δ)
    (hz : |z.im| < 1) :
    ‖-(2 * (δ : ℂ) ^ 2 * (z - a))‖ ≤ 2 * δ ^ 2 * (|z.re - a| + 1) := by
  have hza : ‖z - (a : ℂ)‖ ≤ |z.re - a| + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - (a : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h
    linarith
  have hnorm : ‖-(2 * (δ : ℂ) ^ 2 * (z - a))‖ = 2 * δ ^ 2 * ‖z - (a : ℂ)‖ := by
    simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hza (by positivity)

/-- The scalar estimate behind the bound: `|c| e^{D₀²} e^{-(δ s)²} · 2 δ² (|s| + 1)` is at most
`M₀ e^{D₀²} (D₀ + 2 D₀²)` when `|c| ≤ M₀` and `0 ≤ δ ≤ D₀`. -/
private theorem expInterpolantDeriv_core_bound (s δ D₀ M₀ c : ℝ) (hδ : 0 ≤ δ) (hδD : δ ≤ D₀)
    (hM₀ : 0 ≤ M₀) (hc : |c| ≤ M₀) :
    |c| * (Real.exp (D₀ ^ 2) * Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1)))
      ≤ M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) := by
  have hG : 0 < Real.exp (D₀ ^ 2) := Real.exp_pos _
  have hE1 : Real.exp (-(δ * s) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (δ * s)]
  have hy : 2 * (δ * |s|) * Real.exp (-(δ * |s|) ^ 2) ≤ 1 :=
    expInterpolantDeriv_two_mul_exp_le (δ * |s|)
  have hsq : (δ * |s|) ^ 2 = (δ * s) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  rw [hsq] at hy
  have hδ2 : δ ^ 2 ≤ D₀ ^ 2 := by nlinarith
  have h1 : Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * |s|) ≤ D₀ := by
    calc Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * |s|)
        = δ * (2 * (δ * |s|) * Real.exp (-(δ * s) ^ 2)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hy hδ
      _ = δ := mul_one δ
      _ ≤ D₀ := hδD
  have h2 : Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2) ≤ 2 * D₀ ^ 2 := by
    have h4 : Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2) ≤ 1 * (2 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right hE1 (by positivity)
    linarith
  have hEA : Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1)) ≤ D₀ + 2 * D₀ ^ 2 := by
    have h5 : Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1))
        = Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * |s|)
          + Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2) := by
      ring
    rw [h5]
    linarith
  have hEA0 : 0 ≤ Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1)) := by positivity
  calc |c| * (Real.exp (D₀ ^ 2) * Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1)))
      = |c| * Real.exp (D₀ ^ 2) * (Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1))) := by
        ring
    _ ≤ M₀ * Real.exp (D₀ ^ 2) * (Real.exp (-(δ * s) ^ 2) * (2 * δ ^ 2 * (|s| + 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hG.le) hEA0
    _ ≤ M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hEA (mul_nonneg hM₀ hG.le)

/-- The coordinate `w ↦ b₀ + c · exp (-(δ (w - a))²)` has derivative
`c · (exp (-(δ (z - a))²) · (-2 δ² (z - a)))` at `z`. -/
private theorem expInterpolantDeriv_gauss_hasDerivAt (b₀ c δ a : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (b₀ : ℂ) + (c : ℂ) * Complex.exp (-((δ : ℂ) * (w - a)) ^ 2))
      ((c : ℂ) * (Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) * (-(2 * (δ : ℂ) ^ 2 * (z - a)))))
      z := by
  have hA : HasDerivAt (fun w : ℂ => (δ : ℂ) * (w - a)) ((δ : ℂ) * 1) z :=
    ((hasDerivAt_id' z).sub_const (a : ℂ)).const_mul (δ : ℂ)
  have hG : HasDerivAt (fun w : ℂ => -(((δ : ℂ) * (w - a)) * ((δ : ℂ) * (w - a))))
      (-(((δ : ℂ) * 1) * ((δ : ℂ) * (z - a)) + ((δ : ℂ) * (z - a)) * ((δ : ℂ) * 1))) z :=
    (hA.mul hA).neg
  have hF := ((hG.cexp.const_mul (c : ℂ)).const_add (b₀ : ℂ))
  have hX : ∀ w : ℂ, -((δ : ℂ) * (w - a)) ^ 2 = -(((δ : ℂ) * (w - a)) * ((δ : ℂ) * (w - a))) :=
    fun w => by ring
  have hfun : (fun w : ℂ => (b₀ : ℂ) + (c : ℂ) * Complex.exp (-((δ : ℂ) * (w - a)) ^ 2)) =
      fun w : ℂ => (b₀ : ℂ) + (c : ℂ) * Complex.exp (-(((δ : ℂ) * (w - a)) * ((δ : ℂ) * (w - a)))) := by
    funext w
    rw [hX w]
  rw [hfun]
  refine hF.congr_deriv ?_
  rw [hX z]
  ring

/- Proof sketch. Coordinatewise (`pi_norm_le_iff_of_nonneg`), the derivative of
`fun z => b j + (x j - b j) * exp (-(δ (z - a)) ^ 2)` is `(x j - b j) * (-2 δ² (z - a)) *
exp (-(δ (z - a)) ^ 2)` (`HasDerivAt.cexp`, `hasDerivAt_pi`). Write `z - a = s + i t` with
`|t| < 1`: `‖exp (-(δ (z - a)) ^ 2)‖ = exp (-(δ s) ^ 2 + (δ t) ^ 2) ≤ exp (D₀ ^ 2) * exp (-(δ s) ^ 2)`,
and `2 δ² ‖z - a‖ ≤ 2 δ² |s| + 2 δ²`. Since `y * exp (-y ^ 2) ≤ 1 / 2` for `y ≥ 0`
(`Real.add_one_le_exp` at `y ^ 2`), `2 δ² |s| exp (-(δ s) ^ 2) ≤ δ ≤ D₀`. Hence each coordinate is at
most `M₀ * exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2)`.
source: 04-calculus.tex:46–62 (the full-strip bounds of the Gaussian bumps).
constants: `M₀ * exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2)`. -/
/-- On the unit strip a Gaussian interpolant has a derivative bounded by its displacement, its rate
bound and nothing else. Source: 04-calculus.tex:46–62. -/
theorem expInterpolant_deriv_le {n : ℕ} (b x : Space n) (δ a D₀ M₀ : ℝ) (hδ : 0 ≤ δ)
    (hδD : δ ≤ D₀) (hM₀ : 0 ≤ M₀) (hx : ∀ j, |x j - b j| ≤ M₀) (z : ℂ) (hz : |z.im| < 1) :
    ‖deriv (expInterpolant b x δ a) z‖ ≤ M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) := by
  have hD0 : 0 ≤ D₀ := hδ.trans hδD
  have hR : 0 ≤ M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) :=
    mul_nonneg (mul_nonneg hM₀ (Real.exp_pos _).le) (add_nonneg hD0 (by positivity))
  have hcoord : ∀ j : Fin n,
      HasDerivAt
        (fun w : ℂ => (b j : ℂ) + ((x j - b j : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) * (w - a)) ^ 2))
        (((x j - b j : ℝ) : ℂ) *
          (Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) * (-(2 * (δ : ℂ) ^ 2 * (z - a))))) z := by
    intro j
    exact expInterpolantDeriv_gauss_hasDerivAt (b j) (x j - b j) δ a z
  have hD : HasDerivAt (expInterpolant b x δ a)
      (fun j => ((x j - b j : ℝ) : ℂ) *
        (Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) * (-(2 * (δ : ℂ) ^ 2 * (z - a))))) z :=
    hasDerivAt_pi.mpr fun j => hcoord j
  rw [HasDerivAt.deriv hD, pi_norm_le_iff_of_nonneg hR]
  intro j
  have hc : ‖((x j - b j : ℝ) : ℂ)‖ = |x j - b j| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, hc]
  calc |x j - b j| * (‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖ *
        ‖-(2 * (δ : ℂ) ^ 2 * (z - a))‖)
      ≤ |x j - b j| * (Real.exp (D₀ ^ 2) * Real.exp (-(δ * (z.re - a)) ^ 2) *
          (2 * δ ^ 2 * (|z.re - a| + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul (expInterpolantDeriv_gauss_norm_le z a δ D₀ hδ hδD hz)
          (expInterpolantDeriv_factor_norm z a δ hδ hz) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ ≤ M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) :=
        expInterpolantDeriv_core_bound (z.re - a) δ D₀ M₀ (x j - b j) hδ hδD hM₀ (hx j)

end Hilbert16.OneRateLayers.PathSupply
