import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `BoundedBackgroundJets`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Bounded actual jets on the specified independent-coordinate domains. -/
structure BoundedBackgroundJets {n p : ℕ}
    (f : ℕ → Space n → Space p) (domain : ℕ → Set (Space n)) where
  smooth : ∀ q, ContDiffOn ℝ ⊤ (f q) (domain q)
  bounds : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ q x, x ∈ domain q →
    ‖iteratedFDeriv ℝ j (f q) x‖ ≤ C
