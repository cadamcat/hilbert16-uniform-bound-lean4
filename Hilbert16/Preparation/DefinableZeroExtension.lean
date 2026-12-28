import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialPullback
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.ZeroExtensionStatement
/-!
# Definable extension by zero

A scalar function definable on a definable domain admits a globally
definable extension by zero.
-/

namespace Hilbert16.Preparation

open Set

/-- Extend a definable scalar function by zero outside its domain. -/
theorem definable_zero_extension_proof : DefinableZeroExtension := by
  classical
  intro n S f hS hf
  let g : Space n → ℝ := fun x => if x ∈ S then f x else 0
  have houtside : GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∉ S ∧ z (Fin.last n) = 0} := by
    have hdomain : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∉ S} := by
      convert hS.compl.coordinatePreimage
        (Fin.castSucc : Fin n → Fin (n + 1)) using 1
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rfl
    have hzero : GloballySubanalytic {z : Space (n + 1) |
        z (Fin.last n) = 0} := by
      convert (GloballySubanalytic.polynomial_eq
        (MvPolynomial.X (Fin.last n)) (0 : MvPolynomial (Fin (n + 1)) ℝ)) using 1
      ext z
      simp
    exact hdomain.inter hzero
  have hgraph : GloballySubanalyticOn univ g := by
    unfold GloballySubanalyticOn
    have hpieces : GloballySubanalytic
        ({z : Space (n + 1) |
            Fin.init z ∈ S ∧ z (Fin.last n) = f (Fin.init z)} ∪
          {z : Space (n + 1) |
            Fin.init z ∉ S ∧ z (Fin.last n) = 0}) :=
      hf.union houtside
    convert hpieces using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_union]
    by_cases hz : Fin.init z ∈ S <;> simp [g, hz]
  refine ⟨g, hgraph, ?_, ?_⟩
  · intro x hx
    simp [g, hx]
  · intro x hx
    simp [g, hx]

example : DefinableZeroExtension := definable_zero_extension_proof

#print axioms definable_zero_extension_proof

end Hilbert16.Preparation
