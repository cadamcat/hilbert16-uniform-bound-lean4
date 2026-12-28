import Hilbert16.Preparation.PolynomialEvaluation
import Hilbert16.Preparation.SimpleRootGraph
import Hilbert16.Preparation.Statements
/-!
# Analytic roots of polynomial families

A simple real root extends to an analytic parameter branch when the
polynomial coefficients are analytic and the degree is locally bounded.
The local zero set is exactly the graph of that branch.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A simple root in an analytic polynomial family has a local analytic root graph. -/
theorem exists_analytic_polynomial_root {n d : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {b : ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hroot : (P a).eval b = 0)
    (hsimple : (P a).derivative.eval b ≠ 0) :
    ∃ g : Space n → ℝ, AnalyticAt ℝ g a ∧ g a = b ∧
      (∀ᶠ x in 𝓝 a, (P x).eval (g x) = 0) ∧
      ∀ᶠ z in 𝓝 (a, b), (P z.1).eval z.2 = 0 ↔ z.2 = g z.1 := by
  exact AnalyticAt.exists_implicit_graph_of_simple_root
    (analyticAt_polynomialFamily_eval hcoeff hdeg) hroot
    ((P a).hasDerivAt b) hsimple

end Hilbert16.Preparation
