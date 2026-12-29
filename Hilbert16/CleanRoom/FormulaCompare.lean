import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.RealInputs
/-! # Packet formulas evaluated on two close families of slots -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count n m k : ℕ}

/-- The monomials read by a formula. -/
def Monomials : PacketFormula count n m k → Set (Space m)
  | .base _ => ∅
  | .ordinary _ => ∅
  | .const _ => ∅
  | .monomial γ => {γ}
  | .add f g => Monomials f ∪ Monomials g
  | .mul f g => Monomials f ∪ Monomials g
  | .deriv _ f => Monomials f
  | .freeDeriv _ f => Monomials f
  | .analytic _ _ _ args => ⋃ i, Monomials (args i)

variable (a : ℕ → Space (n + k)) (ρ : ℕ → ℝ) (power : ℕ)
  (base' : ℕ → Fin count → Space (n + k) → ℝ) (scale' : ℕ → Space (n + k) → Space m)

variable (B : ℕ) (base : ℕ → Fin count → Space (n + k) → ℝ) (scale : ℕ → Space (n + k) → Space m)

variable {a ρ power base' scale' B base scale}

end PacketFormula

end Hilbert16.CleanRoom
