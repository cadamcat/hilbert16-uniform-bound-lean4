import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# The integral of a decaying exponential over an interval
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. An antiderivative of `ρ ↦ exp (d - c ρ)` is `ρ ↦ -exp (d - c ρ)/c`
(`HasDerivAt.exp`, `hasDerivAt_id`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, continuity for integrability),
so the integral is `(exp (d - c a) - exp (d - c b))/c ≤ exp (d - c a)/c` (`Real.exp_pos`, `div_le_div_of_nonneg_right`).
Alternatively `integral_comp_mul_left`-style substitution and `integral_exp`. -/
/-- `∫ ρ in a..b, exp (d - c ρ) ≤ exp (d - c a) / c` for `c > 0` and `a ≤ b`. -/
theorem integral_exp_sub_mul_le {a b c d : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ ρ in a..b, Real.exp (d - c * ρ) ≤ Real.exp (d - c * a) / c := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun ρ : ℝ => -Real.exp (d - c * ρ) / c) (Real.exp (d - c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun ρ : ℝ => d - c * ρ) (-c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_sub d
    have h2 : HasDerivAt (fun ρ : ℝ => Real.exp (d - c * ρ))
        (Real.exp (d - c * x) * (-c)) x := h1.exp
    have h3 : HasDerivAt (fun ρ : ℝ => -Real.exp (d - c * ρ) / c)
        (-(Real.exp (d - c * x) * (-c)) / c) x := h2.neg.div_const c
    refine h3.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun ρ : ℝ => Real.exp (d - c * ρ)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun ρ : ℝ => Real.exp (d - c * ρ)).intervalIntegrable a b
  have hFTC : ∫ ρ in a..b, Real.exp (d - c * ρ)
      = -Real.exp (d - c * b) / c - -Real.exp (d - c * a) / c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun ρ : ℝ => -Real.exp (d - c * ρ) / c)
      (f' := fun ρ : ℝ => Real.exp (d - c * ρ)) hab (by fun_prop)
      (fun x hx => hderiv x (by rw [Set.uIcc_of_le hab]; exact Set.Ioo_subset_Icc_self hx)) hint
  have hval : -Real.exp (d - c * b) / c - -Real.exp (d - c * a) / c
      = (Real.exp (d - c * a) - Real.exp (d - c * b)) / c := by ring
  rw [hFTC, hval, div_le_div_iff_of_pos_right hc]
  linarith [Real.exp_pos (d - c * b)]

end Hilbert16.MixedLayers
