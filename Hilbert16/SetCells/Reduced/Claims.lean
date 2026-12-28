import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Algebra
import Hilbert16.SetCells.Reduced.Defs
/-!
# The composition claim

Claim `A` in dimension `n`: an analytic function of finitely many bounded
reduced functions, analytic near the closure of their joint range, is reduced.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- Analytic functions of bounded reduced functions are reduced. -/
def AClaim (n : ℕ) : Prop :=
  ∀ (m : ℕ) (g : Fin m → Space n → ℝ), (∀ i, R n (g i)) →
    Bornology.IsBounded (range fun x i => g i x) →
    ∀ (F : Space m → ℝ) (O : Set (Space m)), IsOpen O →
      closure (range fun x i => g i x) ⊆ O → AnalyticOnNhd ℝ F O →
        R n (fun x => F (fun i => g i x))

end Hilbert16.SetCells.Reduced
