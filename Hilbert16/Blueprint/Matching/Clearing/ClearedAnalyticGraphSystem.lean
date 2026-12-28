import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Systems

/-!
# `ClearedAnalyticGraphSystem`

One declaration of `Hilbert16.Blueprint.Matching.Clearing`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace OpenSystem.Expression

variable {a n m extra : ℕ} {S : OpenSystem a n m}

end OpenSystem.Expression

/-- Cleared analytic equations have exactly the original lifted zero germs
on an open retained restriction near the finite limiting tuple. -/
structure ClearedAnalyticGraphSystem {a n m extra k : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (H : RegularGraph (a + n + extra) k)
    (b : Space ((a + n + extra) + k)) where
  equationCount : ℕ
  equation : Space ((a + n + extra) + k) → Space equationCount
  analytic : AnalyticAt ℝ equation b
  domain : Set (Space ((a + n + extra) + k))
  domain_open : IsOpen domain
  retains : ∀ z ∈ domain, (fun j => z (Fin.castAdd k j)) ∈ G.domain
  neighborhood : Set (Space ((a + n + extra) + k))
  neighborhood_open : IsOpen neighborhood
  contains : b ∈ neighborhood
  zeros : ∀ z ∈ neighborhood, (z ∈ domain ∧ equation z = 0) ↔
    z ∈ (fun x => Fin.append x (H.branch x)) '' (G.zeros ∩ H.base)
