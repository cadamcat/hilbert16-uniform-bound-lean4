import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Composition of definable functions on their actual domains -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalytic_definable_preimage {n m : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Fin m → Space n → ℝ)
    (hf : ∀ j, GloballySubanalyticOn B (f j)) {C : Set (Space m)}
    (hC : GloballySubanalytic C) :
    GloballySubanalytic {p | p ∈ B ∧ (fun j => f j p) ∈ C} := by
  have hT := hC.polynomialPreimage (fun j => MvPolynomial.X (Fin.natAdd n j))
  have h := globallySubanalytic_tuple_preimage hB f hf hT
  simpa only [mem_setOf_eq, MvPolynomial.eval_X, Fin.append_right] using h

theorem globallySubanalyticOn_comp_tuple {n m : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Fin m → Space n → ℝ)
    (hf : ∀ j, GloballySubanalyticOn B (f j)) {C : Set (Space m)}
    {g : Space m → ℝ} (hg : GloballySubanalyticOn C g) :
    GloballySubanalyticOn {p | p ∈ B ∧ (fun j => f j p) ∈ C}
      (fun p => g (fun j => f j p)) := by
  let B' : Set (Space (n + 1)) := {q | Fin.init q ∈ B}
  have hB' : GloballySubanalytic B' := by
    simpa only [MvPolynomial.eval_X, B', Fin.init_def] using
      hB.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  have hf' (j : Fin m) : GloballySubanalyticOn B' (fun q => f j (Fin.init q)) := by
    simpa only [MvPolynomial.eval_X, B', Fin.init_def] using
      globallySubanalyticOn_polynomial_preimage (hf j) (fun i => MvPolynomial.X i.castSucc)
  let ψ : Fin (m + 1) → MvPolynomial (Fin (n + 1 + m)) ℝ :=
    Fin.snoc (fun j => MvPolynomial.X (Fin.natAdd (n + 1) j))
      (MvPolynomial.X (Fin.castAdd m (Fin.last n)))
  have hT := hg.polynomialPreimage ψ
  have heval (q : Space (n + 1 + m)) : (fun j => MvPolynomial.eval q (ψ j)) =
      Fin.snoc (fun j => q (Fin.natAdd (n + 1) j)) (q (Fin.castAdd m (Fin.last n))) := by
    funext j
    exact Fin.lastCases (by simp [ψ]) (fun k => by simp [ψ]) j
  simp only [heval, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] at hT
  have h := globallySubanalytic_tuple_preimage hB' (fun j q => f j (Fin.init q)) hf' hT
  unfold GloballySubanalyticOn
  convert h using 1
  ext q
  simp only [B', mem_setOf_eq, Fin.append_left, Fin.append_right, and_assoc]

#print axioms globallySubanalytic_definable_preimage
#print axioms globallySubanalyticOn_comp_tuple

end Hilbert16.ScalarSubdivision
