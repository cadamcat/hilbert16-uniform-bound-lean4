import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `AnchorBackgroundJets`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Smooth actual jets near the anchors, one finite request at a time: the
functions are smooth and bounded on the specified domains, and for each jet
order the jets through that order are bounded on the part of the domains within
an ordinary radius of the points, for all large indices. The radius may depend
on the order, as for every finite request of the packet calculus.
Source: `02-flags.tex:563–568`; `04-calculus.tex:154–158,227–229`;
`05-elimination.tex:118–131`. -/
structure AnchorBackgroundJets {N p : ℕ}
    (f : ℕ → Space N → Space p) (domain : ℕ → Set (Space N)) (point : ℕ → Space N) where
  smooth : ∀ q, ContDiffOn ℝ ⊤ (f q) (domain q)
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ q x, x ∈ domain q → ‖iteratedFDeriv ℝ 0 (f q) x‖ ≤ C
  bounds : ∀ order : ℕ, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ q in atTop, ∀ x, x ∈ domain q →
    dist x (point q) < r → ∀ j, j ≤ order → ‖iteratedFDeriv ℝ j (f q) x‖ ≤ C
