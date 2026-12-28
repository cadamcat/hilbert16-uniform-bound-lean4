import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
/-!
# Restricting definable scalar functions

Restricting a definable function to a definable subset of its domain
preserves definability by intersection of its graph with that subset.
-/

namespace Hilbert16.Preparation

/-- Definability of a scalar function persists on a definable subdomain. -/
theorem GloballySubanalyticOn.mono {n : ℕ}
    {S T : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn T f) (hS : GloballySubanalytic S)
    (hST : S ⊆ T) : GloballySubanalyticOn S f := by
  have hdomain : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ S} :=
    hS.coordinatePreimage Fin.castSucc
  unfold GloballySubanalyticOn
  convert hdomain.inter hf using 1
  ext z
  change (Fin.init z ∈ S ∧ z (Fin.last n) = f (Fin.init z)) ↔
    (Fin.init z ∈ S ∧ Fin.init z ∈ T ∧ z (Fin.last n) = f (Fin.init z))
  constructor
  · rintro ⟨hz, hvalue⟩
    exact ⟨hz, hST hz, hvalue⟩
  · rintro ⟨hz, _, hvalue⟩
    exact ⟨hz, hvalue⟩

end Hilbert16.Preparation
