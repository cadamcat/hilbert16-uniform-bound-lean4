import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Coordinate substitutions and polynomial comparisons

Coordinate substitutions and polynomial equalities or inequalities preserve
the concrete restricted analytic definability predicate.
-/

namespace Hilbert16.Preparation

open Set

namespace GloballySubanalytic

/-- Substitution of coordinate functions preserves definability. -/
theorem coordinatePreimage {m n : ℕ} {T : Set (Space n)}
    (hT : GloballySubanalytic T) (r : Fin n → Fin m) :
    GloballySubanalytic {x : Space m | (fun j => x (r j)) ∈ T} := by
  simpa only [MvPolynomial.eval_X] using
    hT.polynomialPreimage (fun j => MvPolynomial.X (r j))

/-- A coordinate substitution with one distinguished final coordinate preserves definability. -/
theorem snocCoordinatePreimage {m n : ℕ} {T : Set (Space (n + 1))}
    (hT : GloballySubanalytic T) (r : Fin n → Fin m) (j : Fin m) :
    GloballySubanalytic {x : Space m | Fin.snoc (x ∘ r) (x j) ∈ T} := by
  convert hT.coordinatePreimage (Fin.snoc r j) using 1
  ext x
  change (Fin.snoc (x ∘ r) (x j) ∈ T) ↔ (x ∘ Fin.snoc r j ∈ T)
  rw [Fin.comp_snoc]

/-- A strict comparison of two polynomial functions defines a definable set. -/
theorem polynomial_lt {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    GloballySubanalytic {x | MvPolynomial.eval x p < MvPolynomial.eval x q} := by
  simpa only [map_sub, sub_pos] using GloballySubanalytic.polynomial (q - p)

/-- Equality of two polynomial functions defines a definable set. -/
theorem polynomial_eq {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    GloballySubanalytic {x | MvPolynomial.eval x p = MvPolynomial.eval x q} := by
  convert (polynomial_lt p q).compl.inter (polynomial_lt q p).compl using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
  constructor
  · intro h
    exact ⟨h.ge, h.le⟩
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm h₂ h₁

end GloballySubanalytic

end Hilbert16.Preparation
