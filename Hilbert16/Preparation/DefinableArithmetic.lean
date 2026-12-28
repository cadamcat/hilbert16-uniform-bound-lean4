import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
/-!
# Arithmetic of definable scalar functions

Polynomial combinations give definability of constants, binary sums and
products on a definable domain. Finite sums then follow by induction.
-/

namespace Hilbert16.Preparation

open Set
open scoped BigOperators

/-- Constant scalar functions on a definable domain are definable. -/
theorem GloballySubanalyticOn.const {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (c : ℝ) :
    GloballySubanalyticOn B (fun _ => c) := by
  simpa only [MvPolynomial.eval_C] using
    GloballySubanalyticOn.polynomialCombination hB
      (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i) (MvPolynomial.C c)

/-- The sum of two definable scalar functions on a definable domain is definable. -/
theorem GloballySubanalyticOn.add {n : ℕ} {B : Set (Space n)} {f g : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hg : GloballySubanalyticOn B g)
    (hB : GloballySubanalytic B) :
    GloballySubanalyticOn B (fun x => f x + g x) := by
  let F : Fin 2 → Space n → ℝ := fun i => if i = 0 then f else g
  have hF (i : Fin 2) : GloballySubanalyticOn B (F i) := by
    by_cases hi : i = 0
    · simpa [F, hi] using hf
    · simpa [F, hi] using hg
  apply (GloballySubanalyticOn.polynomialCombination hB F hF
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2))).congr
  intro x _
  change MvPolynomial.eval (fun i => F i x)
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) = f x + g x
  rw [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_X]
  simp [F]

/-- The product of two definable scalar functions on a definable domain is definable. -/
theorem GloballySubanalyticOn.mul {n : ℕ} {B : Set (Space n)} {f g : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hg : GloballySubanalyticOn B g)
    (hB : GloballySubanalytic B) :
    GloballySubanalyticOn B (fun x => f x * g x) := by
  let F : Fin 2 → Space n → ℝ := fun i => if i = 0 then f else g
  have hF (i : Fin 2) : GloballySubanalyticOn B (F i) := by
    by_cases hi : i = 0
    · simpa [F, hi] using hf
    · simpa [F, hi] using hg
  apply (GloballySubanalyticOn.polynomialCombination hB F hF
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))).congr
  intro x _
  change MvPolynomial.eval (fun i => F i x)
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) = f x * g x
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
  simp [F]

/-- Finite sums of definable scalar functions on a definable domain are definable. -/
theorem GloballySubanalyticOn.finset_sum {n : ℕ} {ι : Type}
    {B : Set (Space n)} {f : ι → Space n → ℝ}
    (hB : GloballySubanalytic B) (s : Finset ι)
    (hf : ∀ i ∈ s, GloballySubanalyticOn B (f i)) :
    GloballySubanalyticOn B (fun x => ∑ i ∈ s, f i x) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using GloballySubanalyticOn.const hB 0
  | @insert i s hi ih =>
      intro hf
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self i s)).add
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) hB

end Hilbert16.Preparation
