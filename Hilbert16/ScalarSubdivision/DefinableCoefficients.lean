import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PolynomialRoots
/-! # Definable coefficients of polynomial families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalyticOn_add {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn B f)
    (hg : GloballySubanalyticOn B g) :
    GloballySubanalyticOn B (fun x => f x + g x) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hf)
    ![f, g] (fun j => by fin_cases j <;> assumption)
    (MvPolynomial.X 0 + MvPolynomial.X 1)
  simpa using h

theorem globallySubanalyticOn_finset_sum {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {ι : Type*} (s : Finset ι) (f : ι → Space n → ℝ)
    (hf : ∀ i ∈ s, GloballySubanalyticOn B (f i)) :
    GloballySubanalyticOn B (fun x => ∑ i ∈ s, f i x) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using globallySubanalytic_polynomialGraphOn hB 0
  | @insert i s hi ih =>
    intro hf
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using
      globallySubanalyticOn_add (hf i (Finset.mem_insert_self _ _)) hs

/-- Every coefficient is definable on the specified parameter base. -/
def DefinablePolynomialFamily {n : ℕ} (B : Set (Space n))
    (P : Space n → Polynomial ℝ) : Prop :=
  ∀ k : ℕ, GloballySubanalyticOn B (fun x => (P x).coeff k)

namespace DefinablePolynomialFamily

variable {n : ℕ} {B : Set (Space n)} {P Q : Space n → Polynomial ℝ}

theorem constant (hB : GloballySubanalytic B) (P : Polynomial ℝ) :
    DefinablePolynomialFamily B (fun _ => P) := by
  intro k
  simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C (P.coeff k))

theorem C {f : Space n → ℝ} (hB : GloballySubanalytic B)
    (hf : GloballySubanalyticOn B f) :
    DefinablePolynomialFamily B (fun x => Polynomial.C (f x)) := by
  intro k
  cases k with
  | zero => simpa using hf
  | succ k => simpa using globallySubanalytic_polynomialGraphOn hB 0

theorem add (hP : DefinablePolynomialFamily B P) (hQ : DefinablePolynomialFamily B Q) :
    DefinablePolynomialFamily B (fun x => P x + Q x) := by
  intro k
  simpa only [Polynomial.coeff_add] using globallySubanalyticOn_add (hP k) (hQ k)

theorem sub (hP : DefinablePolynomialFamily B P) (hQ : DefinablePolynomialFamily B Q) :
    DefinablePolynomialFamily B (fun x => P x - Q x) := by
  intro k
  simpa only [one_mul, Polynomial.coeff_sub] using
    globallySubanalyticOn_signed_sub (hP k) (hQ k) 1

theorem mul (hB : GloballySubanalytic B) (hP : DefinablePolynomialFamily B P)
    (hQ : DefinablePolynomialFamily B Q) :
    DefinablePolynomialFamily B (fun x => P x * Q x) := by
  intro k
  simpa only [Polynomial.coeff_mul] using globallySubanalyticOn_finset_sum hB
    (Finset.HasAntidiagonal.antidiagonal k) (fun ij x => (P x).coeff ij.1 * (Q x).coeff ij.2)
    (fun ij _ => globallySubanalyticOn_mul (hP ij.1) (hQ ij.2))

theorem eval₂ {m : ℕ} (hB : GloballySubanalytic B)
    (f : MvPolynomial (Fin m) ℝ) (g : Fin m → Space n → Polynomial ℝ)
    (hg : ∀ i, DefinablePolynomialFamily B (g i)) :
    DefinablePolynomialFamily B
      (fun x => MvPolynomial.eval₂ Polynomial.C (fun i => g i x) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval₂_C] using constant hB (Polynomial.C c)
  | add f g hf hg => simpa only [MvPolynomial.eval₂_add] using hf.add hg
  | mul_X f i hf =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hf.mul hB (hg i)

end DefinablePolynomialFamily

theorem fiberPolynomial_definable {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    {B : Set (Space n)} (hB : GloballySubanalytic B) :
    DefinablePolynomialFamily B (fiberPolynomial f) := by
  apply DefinablePolynomialFamily.eval₂ hB f
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using DefinablePolynomialFamily.constant hB Polynomial.X
  · simpa only [Fin.snoc_castSucc, MvPolynomial.eval_X] using
      DefinablePolynomialFamily.C hB (globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X j))

#print axioms DefinablePolynomialFamily.eval₂
#print axioms fiberPolynomial_definable

end Hilbert16.ScalarSubdivision
