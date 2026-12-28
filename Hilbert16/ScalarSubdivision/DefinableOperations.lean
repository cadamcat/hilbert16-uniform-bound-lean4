import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Polynomial operations on definable scalar functions -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalyticOn_polynomial_operation {n m : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Fin m → Space n → ℝ)
    (hf : ∀ j, GloballySubanalyticOn B (f j)) (P : MvPolynomial (Fin m) ℝ) :
    GloballySubanalyticOn B (fun p => MvPolynomial.eval (fun j => f j p) P) := by
  let B' : Set (Space (n + 1)) := {q | Fin.init q ∈ B}
  have hB' : GloballySubanalytic B' := by
    simpa only [MvPolynomial.eval_X, B', Fin.init_def] using
      hB.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  have hf' (j : Fin m) : GloballySubanalyticOn B' (fun q => f j (Fin.init q)) := by
    simpa only [MvPolynomial.eval_X, B', Fin.init_def] using globallySubanalyticOn_polynomial_preimage
      (hf j) (fun i => MvPolynomial.X i.castSucc)
  let T : MvPolynomial (Fin (n + 1 + m)) ℝ :=
    MvPolynomial.X (Fin.castAdd m (Fin.last n)) - MvPolynomial.rename (Fin.natAdd (n + 1)) P
  have h := globallySubanalytic_tuple_preimage hB'
    (fun j q => f j (Fin.init q)) hf' (globallySubanalytic_polynomial_eq T)
  unfold GloballySubanalyticOn
  convert h using 1
  ext q
  simp only [B', T, mem_setOf_eq, map_sub, MvPolynomial.eval_X,
    Fin.append_left, MvPolynomial.eval_rename, Function.comp_def, Fin.append_right,
    sub_eq_zero]

theorem globallySubanalyticOn_signed_sub {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn B f)
    (hg : GloballySubanalyticOn B g) (σ : ℝ) :
    GloballySubanalyticOn B (fun p => σ * (f p - g p)) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hf)
    ![f, g] (fun j => by fin_cases j <;> assumption)
    (MvPolynomial.C σ * (MvPolynomial.X 0 - MvPolynomial.X 1))
  simpa using h

#print axioms globallySubanalyticOn_polynomial_operation
#print axioms globallySubanalyticOn_signed_sub

end Hilbert16.ScalarSubdivision
