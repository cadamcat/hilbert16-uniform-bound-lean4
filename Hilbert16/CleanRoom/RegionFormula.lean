import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.RegionCalculus
/-! # Packet formulas evaluated on two close families, on cut power balls -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count n m k : ℕ}

variable (a : ℕ → Space (n + k)) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n + k)))
  (base' : ℕ → Fin count → Space (n + k) → ℝ) (scale' : ℕ → Space (n + k) → Space m)

/-- Every analytic operation is holomorphic on an open domain, and its
arguments, evaluated on the second family, stay on the power balls in the
half of a real ball inside that domain.
Source: `05-elimination.tex:319–332` ("their analytic arguments remain in
a smaller common neighborhood of their regular limits"). -/
def InsideIn : PacketFormula count n m k → Prop
  | .base _ => True
  | .ordinary _ => True
  | .const _ => True
  | .monomial _ => True
  | .add f g => InsideIn f ∧ InsideIn g
  | .mul f g => InsideIn f ∧ InsideIn g
  | .deriv _ f => InsideIn f
  | .freeDeriv _ f => InsideIn f
  | .analytic s G U args => (∀ l, InsideIn (args l)) ∧ IsOpen U ∧ AnalyticOnNhd ℂ G U ∧
      ∃ (w : Space s) (r : ℝ), 0 < r ∧ closedBall w r ⊆ realPoints U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
          (fun l => eval (base' i) (scale' i) (args l) x) ∈ ball w (r / 2)

variable (B : ℕ) (base : ℕ → Fin count → Space (n + k) → ℝ) (scale : ℕ → Space (n + k) → Space m)

variable {a ρ power slice base' scale' B base scale}

end PacketFormula

end Hilbert16.CleanRoom
