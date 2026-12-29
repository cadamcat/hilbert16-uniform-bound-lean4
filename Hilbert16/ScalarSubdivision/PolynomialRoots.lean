import Mathlib.Algebra.Polynomial.Roots
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.RationalFields
/-! # Polynomial fibers and their analytic real root branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def fiberPolynomial {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (Fin.snoc (fun i => Polynomial.C (p i)) Polynomial.X) f

theorem eval_fiberPolynomial {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) (t : ℝ) :
    (fiberPolynomial f p).eval t = MvPolynomial.eval (Fin.snoc p t) f := by
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  have hg : (Polynomial.evalRingHom t) ∘
      Fin.snoc (fun i => Polynomial.C (p i)) Polynomial.X = Fin.snoc p t := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hc, hg, MvPolynomial.eval₂_id]

theorem natDegree_fiberPolynomial_le {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) : (fiberPolynomial f p).natDegree ≤ f.totalDegree := by
  apply natDegree_eval₂_le_totalDegree
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def polynomialNonzeroBase {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) : Set (Space n) :=
  {p | fiberPolynomial f p ≠ 0}

theorem polynomialNonzeroBase_definable {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    GloballySubanalytic (polynomialNonzeroBase f) := by
  classical
  have heq : polynomialNonzeroBase f =
      {p : Space n | ∃ t : ℝ, MvPolynomial.eval (Fin.snoc p t) f ≠ 0} := by
    ext p
    change (fiberPolynomial f p ≠ 0) ↔ ∃ t : ℝ, MvPolynomial.eval (Fin.snoc p t) f ≠ 0
    constructor
    · intro hp
      by_contra! h
      exact hp (Polynomial.zero_of_eval_zero _ (fun t => by
        rw [eval_fiberPolynomial]
        exact h t))
    · rintro ⟨t, ht⟩ hzero
      apply ht
      rw [← eval_fiberPolynomial, hzero, Polynomial.eval_zero]
  rw [heq]
  exact (globallySubanalytic_polynomial_ne f).projection

end Hilbert16.ScalarSubdivision
