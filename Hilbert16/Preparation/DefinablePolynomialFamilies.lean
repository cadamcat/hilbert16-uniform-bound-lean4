import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
/-!
# Definability of polynomial families

Definable coefficient functions and a uniform degree bound give definable
joint evaluation and definable zero relations in definable scalar windows.
-/

namespace Hilbert16.Preparation

open Set
open scoped BigOperators

/-- Agreement on the domain preserves definability of a scalar function. -/
theorem GloballySubanalyticOn.congr {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn B f) (hfg : EqOn f g B) :
    GloballySubanalyticOn B g := by
  unfold GloballySubanalyticOn at hf ⊢
  convert hf using 1
  ext z
  constructor
  · rintro ⟨hz, ht⟩
    exact ⟨hz, ht.trans (hfg hz).symm⟩
  · rintro ⟨hz, ht⟩
    exact ⟨hz, ht.trans (hfg hz)⟩

/-- Constant level sets of definable functions are definable. -/
theorem GloballySubanalyticOn.eq_const {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f) (a : ℝ) :
    GloballySubanalytic {x : Space n | x ∈ B ∧ f x = a} := by
  let p : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i) (MvPolynomial.C a)
  have hp (x : Space n) : (fun j => MvPolynomial.eval x (p j)) = Fin.snoc x a := by
    change (MvPolynomial.eval x) ∘
      Fin.snoc (fun i => MvPolynomial.X i) (MvPolynomial.C a) = _
    rw [Fin.comp_snoc]
    simp only [Function.comp_def, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have h := GloballySubanalytic.polynomialPreimage hf p
  convert h using 1
  ext x
  change (x ∈ B ∧ f x = a) ↔
    (fun j => MvPolynomial.eval x (p j)) ∈
      {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}
  rw [hp]
  change (x ∈ B ∧ f x = a) ↔
    (Fin.init (Fin.snoc x a : Space (n + 1)) ∈ B ∧
      (Fin.snoc x a : Space (n + 1)) (Fin.last n) =
        f (Fin.init (Fin.snoc x a : Space (n + 1))))
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact and_congr_right fun _ => eq_comm

end Hilbert16.Preparation
