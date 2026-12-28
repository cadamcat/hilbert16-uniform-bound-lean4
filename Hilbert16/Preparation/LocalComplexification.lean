import OAI.Analysis.SymmetricDomains.Vector
import Hilbert16.Preparation.Statements
/-!
# Local complexification of real analytic germs

A real analytic scalar function near the origin has a complex analytic
extension whose restriction to the real subspace agrees near the origin.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A real analytic germ admits a complex analytic extension near the origin. -/
theorem AnalyticAt.exists_complexification {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    ∃ F : (Fin n → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ x in 𝓝 (0 : Space n), F (fun j => (x j : ℂ)) = (f x : ℂ) :=
  OAI.Release061.Complexify.scalar hf

end Hilbert16.Preparation
