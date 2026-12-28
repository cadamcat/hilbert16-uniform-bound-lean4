import Mathlib.Analysis.Analytic.Order
import Hilbert16.Preparation.Statements
/-!
# Notation for the analytic inputs of the reduction

Product neighborhoods in `Space (N + 1)`, points of `Space (N + 2)` from
three parts, and generality in the last variable.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- Product neighborhoods as subsets of the evaluation space. -/
noncomputable def snocBox {N : ℕ} (p : Space N × ℝ) : Space (N + 1) := Fin.snoc p.1 p.2

/-- An interval box: product of strict coordinate intervals. -/
def iBox {m : ℕ} (l r : Fin m → ℝ) : Set (Space m) :=
  {x | ∀ i, l i < x i ∧ x i < r i}

/-- Points of the double evaluation space from their three parts. -/
noncomputable def unsnoc2 {N : ℕ} (x : Space N) (y w : ℝ) : Space (N + 2) :=
  Fin.snoc (Fin.snoc x y) w

/-- A function is general in the last variable of order at most `d` at a
point: its restriction to the vertical line through the point has finite
order at most `d`.
Source: refs/lion-rolin-1997-aif-1583.txt:590–596 (fonction y-générale). -/
def yGeneralLE {N : ℕ} (F : Space (N + 1) → ℝ) (w : Space (N + 1)) (d : ℕ) : Prop :=
  analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N) + t))) 0 ≤ (d : ℕ∞)

end Hilbert16.SetCells.Reduced
