import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# The difference of two complex exponentials with separated real parts
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `e^X - e^Y = (X - Y) ∫₀¹ e^{Y + s (X - Y)} ds` (the function `s ↦ e^{Y + s (X - Y)}` has derivative
`(X - Y) e^{Y + s (X - Y)}`; `intervalIntegral.integral_eq_sub_of_hasDerivAt`, or `integral_exp_mul_complex` when
`X ≠ Y`). Take norms (`intervalIntegral.norm_integral_le_of_norm_le` / `norm_integral_le_integral_norm`):
`‖e^{Y + s (X - Y)}‖ = e^{(1 - s) Re Y + s Re X} ≤ e^{b - (1 - s) y}`, and `∫₀¹ e^{b - (1 - s) y} ds = e^b (1 - e^{-y}) / y ≤ e^b / y`
(antiderivative `e^{b - (1 - s) y} / y`). -/
/-- Real part of the point `Y + s (X - Y)` on the segment from `Y` to `X`. -/
private lemma expDiff_re_segment (X Y : ℂ) (s : ℝ) :
    (Y + (s : ℂ) * (X - Y)).re = (1 - s) * Y.re + s * X.re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Fundamental theorem of calculus along the segment: `e^X - e^Y = ∫₀¹ e^{Y + s (X - Y)} (X - Y) ds`. -/
private lemma expDiff_integral_segment (X Y : ℂ) :
    ∫ s in (0 : ℝ)..1, Complex.exp (Y + (s : ℂ) * (X - Y)) * (X - Y) =
      Complex.exp X - Complex.exp Y := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (Y + (t : ℂ) * (X - Y)))
      (Complex.exp (Y + (s : ℂ) * (X - Y)) * (X - Y)) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := (hasDerivAt_id' s).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => Y + (t : ℂ) * (X - Y)) (1 * (X - Y)) s :=
      (h1.mul_const (X - Y)).const_add Y
    simpa only [one_mul] using h2.cexp
  have hcont : Continuous fun s : ℝ => Complex.exp (Y + (s : ℂ) * (X - Y)) * (X - Y) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 1)]
  simp

/-- Integral of the exponential of an affine function of `s` over `[0, 1]`. -/
private lemma expDiff_integral_bound (b y : ℝ) (hy : 0 < y) :
    ∫ s in (0 : ℝ)..1, Real.exp (b - (1 - s) * y) = (Real.exp b - Real.exp (b - y)) / y := by
  have hy0 : y ≠ 0 := hy.ne'
  have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ => b - (1 - t) * y) y s := by
    intro s
    simpa using (((hasDerivAt_id' s).const_sub 1).mul_const y).const_sub b
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.exp (b - (1 - t) * y) / y)
      (Real.exp (b - (1 - s) * y)) s := by
    intro s _
    convert (hlin s).exp.div_const y using 1
    rw [mul_div_assoc, div_self hy0, mul_one]
  have hcont : Continuous fun s : ℝ => Real.exp (b - (1 - s) * y) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  simp [sub_div]

/-- If `Re X ≤ b` and `Re Y ≤ b - y` with `y > 0`, then `‖e^X - e^Y‖ ≤ ‖X - Y‖ e^b / y`. -/
theorem norm_exp_sub_exp_le_div {X Y : ℂ} {b y : ℝ} (hy : 0 < y) (hX : X.re ≤ b) (hY : Y.re ≤ b - y) :
    ‖Complex.exp X - Complex.exp Y‖ ≤ ‖X - Y‖ * Real.exp b / y := by
  -- pointwise bound on the segment
  have hpt : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖Complex.exp (Y + (s : ℂ) * (X - Y)) * (X - Y)‖ ≤ ‖X - Y‖ * Real.exp (b - (1 - s) * y) := by
    intro s hs0 hs1
    have h1s : 0 ≤ 1 - s := by linarith
    have hre : (Y + (s : ℂ) * (X - Y)).re ≤ b - (1 - s) * y := by
      rw [expDiff_re_segment]
      nlinarith [mul_le_mul_of_nonneg_left hY h1s, mul_le_mul_of_nonneg_left hX hs0]
    rw [norm_mul, Complex.norm_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  have hnorm : ‖∫ s in (0 : ℝ)..1, Complex.exp (Y + (s : ℂ) * (X - Y)) * (X - Y)‖ ≤
      ∫ s in (0 : ℝ)..1, ‖X - Y‖ * Real.exp (b - (1 - s) * y) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun s hs => hpt s hs.1.le hs.2) ?_
    exact (by fun_prop : Continuous fun s : ℝ => ‖X - Y‖ * Real.exp (b - (1 - s) * y)).intervalIntegrable 0 1
  rw [expDiff_integral_segment, intervalIntegral.integral_const_mul, expDiff_integral_bound b y hy] at hnorm
  have hbound : (Real.exp b - Real.exp (b - y)) / y ≤ Real.exp b / y :=
    div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hy.le
  calc ‖Complex.exp X - Complex.exp Y‖ ≤ ‖X - Y‖ * ((Real.exp b - Real.exp (b - y)) / y) := hnorm
    _ ≤ ‖X - Y‖ * (Real.exp b / y) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖X - Y‖ * Real.exp b / y := by ring

end Hilbert16.MixedLayers
