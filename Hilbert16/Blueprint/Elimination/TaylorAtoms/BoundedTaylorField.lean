import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `BoundedTaylorField`

One declaration of `Hilbert16.Blueprint.Elimination.TaylorAtoms`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The bounded-jet input furnished by the positive calculus for a base
function. Room is an actual ordinary neighborhood, independent of the small
width; its radius and each finite jet bound may depend on this chosen field.
Source: `05-elimination.tex:270–282,454–470`. -/
structure BoundedTaylorField (n : ℕ) where
  slot : Fin n
  anchor : ℕ → Space n
  center_zero : ∀ q, anchor q slot = 0
  function : ℕ → Space n → ℝ
  domain : ℕ → Set (Space n)
  domain_open : ∀ q, IsOpen (domain q)
  room : ℝ
  room_positive : 0 < room
  room_inside : ∀ q, Metric.ball (anchor q) room ⊆ domain q
  smooth : ∀ q, ContDiffOn ℝ ⊤ (function q) (domain q)
  jet_bounds : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ q x, x ∈ domain q →
    ‖iteratedFDeriv ℝ j (function q) x‖ ≤ C
