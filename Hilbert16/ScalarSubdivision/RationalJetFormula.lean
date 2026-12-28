import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RationalJetNonvanishing
/-! # Exact polynomial numerator formulas for rational derivatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open scoped Topology
open Filter

/-- Successive rational derivatives have the stated polynomial
numerators at every regular denominator point.
Source: 09-subdivision.tex:331–340. -/
theorem rational_jet_formula : RationalJetFormulaStatement := by
  intro P Q k
  induction k with
  | zero =>
    intro z _
    simp only [iteratedDeriv_zero, rationalJetNumerator, zero_add, pow_one]
  | succ k ih =>
    intro z hz
    let T := rationalJetNumerator P Q k
    have hregular : ∀ᶠ w in 𝓝 z, Q.eval w ≠ 0 :=
      (contDiff_eval Q 0).continuous.continuousAt.eventually_ne hz
    have heq : iteratedDeriv k (fun w => P.eval w / Q.eval w) =ᶠ[𝓝 z]
        (fun w => T.eval w / Q.eval w ^ (k + 1)) := by
      filter_upwards [hregular] with w hw
      exact ih w hw
    have hd := (T.hasDerivAt z).fun_div ((Q.hasDerivAt z).fun_pow (k + 1))
      (pow_ne_zero _ hz)
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]
    change ((T.derivative.eval z * Q.eval z ^ (k + 1) -
      T.eval z * ((k + 1 : ℕ) * Q.eval z ^ ((k + 1) - 1) * Q.derivative.eval z)) /
      (Q.eval z ^ (k + 1)) ^ 2) = _
    simp only [rationalJetNumerator, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    change _ = (T.derivative.eval z * Q.eval z -
      (k + 1 : ℂ) * T.eval z * Q.derivative.eval z) / Q.eval z ^ (k + 1 + 1)
    simp only [pow_succ]
    field_simp

#print axioms rational_jet_formula

end Hilbert16.ScalarSubdivision
