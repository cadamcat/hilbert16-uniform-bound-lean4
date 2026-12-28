import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# An exponential integral on the unit interval
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `τ ↦ e^{-a (1 - τ)} / a` has derivative `e^{-a (1 - τ)}` (`HasDerivAt.exp`, chain rule), so by
`intervalIntegral.integral_eq_sub_of_hasDerivAt` the integral is `(1 - e^{-a}) / a ≤ 1 / a` (`Real.exp_pos`). -/
/-- The integral of `e^{-a (1 - τ)}` over `[0, 1]` is at most `1 / a`. -/
theorem integral_exp_neg_mul_one_sub_le {a : ℝ} (ha : 0 < a) :
    ∫ τ in (0 : ℝ)..1, Real.exp (-(a * (1 - τ))) ≤ 1 / a := by
  have ha' : a ≠ 0 := ha.ne'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => Real.exp (-(a * (1 - τ))) / a) (Real.exp (-(a * (1 - x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ => -(a * (1 - τ))) a x := by
      have h := (((hasDerivAt_id' x).const_sub 1).const_mul a).neg
      convert h using 1
      ring
    convert (h1.exp.div_const a) using 1
    rw [mul_div_assoc, div_self ha', mul_one]
  have hcont : Continuous fun τ : ℝ => Real.exp (-(a * (1 - τ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have h1 : Real.exp (-(a * (1 - (1 : ℝ)))) = 1 := by norm_num
  have h0 : 0 ≤ Real.exp (-(a * (1 - (0 : ℝ)))) / a :=
    div_nonneg (Real.exp_pos _).le ha.le
  show Real.exp (-(a * (1 - 1))) / a - Real.exp (-(a * (1 - 0))) / a ≤ 1 / a
  rw [h1]
  linarith

end Hilbert16.MixedLayers
