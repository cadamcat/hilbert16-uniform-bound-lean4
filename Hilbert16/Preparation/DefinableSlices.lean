import Hilbert16.Preparation.DefinablePolynomialPullback
import Hilbert16.Preparation.Statements
/-!
# Fixed-parameter restrictions of definable functions

A parameter slice is a polynomial input map. Restricting a definable
scalar function to such a slice preserves definability on its fiber domain.
-/

namespace Hilbert16.Preparation

/-- Fixing the initial parameter coordinates preserves scalar definability. -/
theorem GloballySubanalyticOn.fixedParameters {k n : ℕ}
    {B : Set (Space (k + n))} {f : Space (k + n) → ℝ}
    (hf : GloballySubanalyticOn B f) (p : Space k) :
    GloballySubanalyticOn {y : Space n | Fin.append p y ∈ B}
      (fun y => f (Fin.append p y)) := by
  let q : Fin (k + n) → MvPolynomial (Fin n) ℝ :=
    Fin.append (fun i : Fin k => MvPolynomial.C (p i))
      (fun j : Fin n => MvPolynomial.X j)
  have hq (y : Space n) :
      (fun j => MvPolynomial.eval y (q j)) = Fin.append p y := by
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [q, Fin.append_left, MvPolynomial.eval_C]
    · simp only [q, Fin.append_right, MvPolynomial.eval_X]
  have h := hf.polynomialPreimage q
  simp only [hq] at h
  exact h

end Hilbert16.Preparation
