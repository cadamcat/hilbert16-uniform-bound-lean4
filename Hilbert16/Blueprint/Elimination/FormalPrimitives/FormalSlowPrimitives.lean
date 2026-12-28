import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.RationalResonanceInverse
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowProfileEuler
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordForcing
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordPolynomials
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `FormalSlowPrimitives`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- Canonically normalized formal primitives for every consecutive subword.
The equation is an identity of actual analytic coefficient functions in all
independent profile/ordinary slots. Its Taylor condition fixes the
integration constants, including every rational resonance.
Source: `06-additive.tex:743–765,791–811`. -/
structure FormalSlowPrimitives {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profileRadius_smaller : profileRadius < A.profileRadius
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameterRadius_smaller : parameterRadius < A.parameterRadius
  polynomial : SlowWordPolynomials (S.count + 1) p
  analytic : ∀ i k j l, i ≤ k → k ≤ length →
    AnalyticOnNhd ℂ (fun x => (polynomial i k j x).coeff l)
      {x | ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < profileRadius ∧
        ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
          parameterRadius}
  empty_word : ∀ i j x, i ≤ length →
    polynomial i i j x = if j = 0 then 1 else 0
  log_degree : ∀ i k j x, i ≤ k → k ≤ length →
    ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < profileRadius →
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
      parameterRadius → (polynomial i k j x).natDegree ≤ k - i
  equation : ∀ (e : Fin length) (k j l : ℕ) x, e.val < k → k ≤ length →
    ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < profileRadius →
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
      parameterRadius →
    ((slowWordDegree A.degree e.val k : ℂ) - (j : ℂ)) *
        (polynomial e.val k j x).coeff l +
      slowProfileEuler (additiveSlowWeight S)
        (fun y => (polynomial e.val k j y).coeff l) x +
      ((l + 1 : ℕ) : ℂ) * (polynomial e.val k j x).coeff (l + 1) =
        (slowWordForcing A polynomial e k j x).coeff l
  canonical : ∀ (e : Fin length) k j (μ : Fin (S.count + 1) → ℕ) η,
    e.val < k → k ≤ length → ‖η - A.parameterCenter‖ < parameterRadius →
    profileTaylorPolynomial (k - e.val) μ (polynomial e.val k j) η =
      rationalResonanceInverse
        ((∑ a, additiveSlowWeight S a * (μ a : ℚ)) +
          slowWordDegree A.degree e.val k - j)
        (profileTaylorPolynomial (k - e.val) μ (slowWordForcing A polynomial e k j) η)
  constant : ℝ
  constant_positive : 0 < constant
  gevrey : ∀ i k j x, i ≤ k → k ≤ length →
    ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < profileRadius →
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
      parameterRadius →
    (∑ l ∈ Finset.range (k - i + 1), ‖(polynomial i k j x).coeff l‖) ≤
      constant ^ (j + 1) * (j.factorial : ℝ)
