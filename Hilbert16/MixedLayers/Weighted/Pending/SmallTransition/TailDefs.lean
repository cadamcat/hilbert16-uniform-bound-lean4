import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
/-!
# Constants of the pole-product estimates of the tree tails

`smallTailBudget f r = (32/(9 f))^r / r!` is the factorial budget of a tree with `r + 1` events and main-cost gap `f`;
`smallPoleConst f λ μ Y₀ S` bounds the remaining factor of the inverse pole product at a point of modulus at most `S`
whose near poles (main cost below `8 (S + 1)`) are at distance at least `λ (μ + (A - Y₀)⁺)`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The factorial budget `(32/(9 f))^r / r!`. -/
def smallTailBudget (f : ℝ) (r : ℕ) : ℝ :=
  (32 / (9 * f)) ^ r / (r.factorial : ℝ)

/-- The near-pole constant of the inverse pole product at a point of modulus at most `S`. -/
def smallPoleConst (f lam μ Y₀ S : ℝ) : ℝ :=
  (2 / (9 * (S + 1)) + 1 / (lam * μ)) *
    Real.exp ((16 * (S + 1) / f + 1) * Real.log (max 1 (9 / (8 * lam))) +
      (4 * Y₀ / f + 1) * Real.log (max 1 (9 * Y₀ / (8 * lam * μ))))

end Hilbert16.MixedLayers
