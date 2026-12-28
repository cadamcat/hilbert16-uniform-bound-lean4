import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Polynomial.Eval.Degree
import Hilbert16.Preparation.Statements
/-!
# Joint analyticity of polynomial-family evaluation

Analytic parameter coefficients and a local bound on the polynomial degree
give joint analyticity in the parameters and the evaluation variable.
The degree bound gives one finite sum representing the evaluation near
the base point.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology BigOperators

/-- A locally bounded-degree polynomial family with analytic coefficients evaluates analytically. -/
theorem analyticAt_polynomialFamily_eval {n d : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {b : ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d) :
    AnalyticAt ℝ (fun z : Space n × ℝ => (P z.1).eval z.2) (a, b) := by
  have hcoeffProd (k : ℕ) :
      AnalyticAt ℝ (fun z : Space n × ℝ => (P z.1).coeff k) (a, b) :=
    (hcoeff k).comp_of_eq
      ((ContinuousLinearMap.fst ℝ (Space n) ℝ).analyticAt (a, b)) rfl
  have hsum : AnalyticAt ℝ (fun z : Space n × ℝ =>
      ∑ k ∈ Finset.range (d + 1), (P z.1).coeff k * z.2 ^ k) (a, b) :=
    (Finset.range (d + 1)).analyticAt_fun_sum fun k _ =>
      (hcoeffProd k).mul
        (((ContinuousLinearMap.snd ℝ (Space n) ℝ).analyticAt (a, b)).pow k)
  apply hsum.congr
  have hfstTend : Tendsto (Prod.fst : Space n × ℝ → Space n)
      (𝓝 (a, b)) (𝓝 a) := continuous_fst.continuousAt.tendsto
  filter_upwards [hfstTend.eventually hdeg] with z hz
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hz) z.2).symm

/-- The vertical derivative of polynomial-family evaluation is its polynomial derivative. -/
theorem polynomialFamily_fderiv_vertical {n d : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {b : ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d) :
    fderiv ℝ (fun z : Space n × ℝ => (P z.1).eval z.2) (a, b) (0, 1) =
      (P a).derivative.eval b := by
  let Eeval : Space n × ℝ → ℝ := fun z => (P z.1).eval z.2
  let L := fderiv ℝ Eeval (a, b)
  have hL : HasFDerivAt Eeval L (a, b) :=
    (analyticAt_polynomialFamily_eval (b := b) hcoeff hdeg).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => Eeval (a, t)) (L (0, 1)) b :=
    hL.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  exact h1.unique ((P a).hasDerivAt b)

end Hilbert16.Preparation
