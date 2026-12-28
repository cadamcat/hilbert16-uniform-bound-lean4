import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet

/-!
# `PiecewiseTaylorData`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Actual residual functions on successive closed intervals, with smooth
extensions to neighborhoods of the endpoints. The first N jets vanish at
zero and the Nth derivatives have one common bound.
Source: 04-calculus.tex:857–887. -/
structure PiecewiseTaylorData (q seams N : ℕ) where
  order_positive : 0 < N
  cut : ℕ → ℝ
  starts_zero : cut 0 = 0
  ordered : ∀ i, i ≤ seams → cut i < cut (i + 1)
  residual : Fin (seams + 1) → ℝ → ComplexSpace q
  room : Fin (seams + 1) → Set ℝ
  room_open : ∀ i, IsOpen (room i)
  interval_room : ∀ i, Icc (cut i.val) (cut (i.val + 1)) ⊆ room i
  smooth : ∀ i, ContDiffOn ℝ N (residual i) (room i)
  initial_zero : ∀ a, a < N → residualCurveJet a (residual 0) 0 = 0
  constant : ℝ
  constant_nonnegative : 0 ≤ constant
  highest_bound : ∀ i t, t ∈ Icc (cut i.val) (cut (i.val + 1)) →
    ‖residualCurveJet N (residual i) t‖ ≤ constant
