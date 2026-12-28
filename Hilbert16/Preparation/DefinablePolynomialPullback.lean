import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
/-!
# Polynomial pullback of definable functions

Pulling back the graph of a scalar function along a polynomial input
map preserves definability on the corresponding preimage domain.
The graph substitution retains the distinguished output coordinate.
-/

namespace Hilbert16.Preparation

open Set

/-- Polynomial input substitution preserves definability of scalar functions. -/
theorem GloballySubanalyticOn.polynomialPreimage {m n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f)
    (p : Fin n → MvPolynomial (Fin m) ℝ) :
    GloballySubanalyticOn
      {x : Space m | (fun j => MvPolynomial.eval x (p j)) ∈ B}
      (fun x => f (fun j => MvPolynomial.eval x (p j))) := by
  let P : Space m → Space n := fun x j => MvPolynomial.eval x (p j)
  let q : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
    Fin.snoc (fun j : Fin n => MvPolynomial.rename Fin.castSucc (p j))
      (MvPolynomial.X (Fin.last m))
  have hq (w : Space (m + 1)) :
      (fun i => MvPolynomial.eval w (q i)) =
        Fin.snoc (P (Fin.init w)) (w (Fin.last m)) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [q, Fin.snoc_last, MvPolynomial.eval_X]
    · simp only [q, Fin.snoc_castSucc, MvPolynomial.eval_rename, P,
        Function.comp_def]
      rfl
  unfold GloballySubanalyticOn at hf ⊢
  convert GloballySubanalytic.polynomialPreimage hf q using 1
  ext w
  change (P (Fin.init w) ∈ B ∧ w (Fin.last m) = f (P (Fin.init w))) ↔
    ((fun i => MvPolynomial.eval w (q i)) ∈
      {v : Space (n + 1) | Fin.init v ∈ B ∧ v (Fin.last n) = f (Fin.init v)})
  rw [hq]
  let v : Space (n + 1) := Fin.snoc (P (Fin.init w)) (w (Fin.last m))
  change (P (Fin.init w) ∈ B ∧ w (Fin.last m) = f (P (Fin.init w))) ↔
    (Fin.init v ∈ B ∧ v (Fin.last n) = f (Fin.init v))
  simp only [v, Fin.init_snoc, Fin.snoc_last]

end Hilbert16.Preparation
