import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.Jump
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData

/-!
# `PiecewiseTaylorBounds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The exact jump sum and its uniform power consequence. A seam belongs
to the sum precisely when its right piece has already been entered.
Source: 04-calculus.tex:869–887. -/
structure PiecewiseTaylorBounds {q seams N : ℕ} (D : PiecewiseTaylorData q seams N) : Prop where
  exact_bound : ∀ i t, t ∈ Icc (D.cut i.val) (D.cut (i.val + 1)) →
    ‖D.residual i t‖ ≤ D.constant * t ^ N / (N.factorial : ℝ) +
      ∑ j : Fin seams, if j.val < i.val then
        ∑ a ∈ Finset.range N,
          ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0
  power_bound : ∀ ε : ℝ, 0 ≤ ε →
    (∀ j a, a < N → ‖D.jump j a‖ ≤ ε * D.cut (j.val + 1) ^ (N - a)) →
    ∀ i t, t ∈ Icc (D.cut i.val) (D.cut (i.val + 1)) →
      ‖D.residual i t‖ ≤
        (D.constant / (N.factorial : ℝ) + (seams * N : ℕ) * ε) * t ^ N
