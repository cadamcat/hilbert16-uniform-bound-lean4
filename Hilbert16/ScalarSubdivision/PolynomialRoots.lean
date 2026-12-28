import Mathlib.Algebra.Polynomial.Roots
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.Definability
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

def realRootRelation {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) : Set (Space (n + 1)) :=
  {q | Fin.init q ∈ polynomialNonzeroBase f ∧ MvPolynomial.eval q f = 0}

theorem realRootRelation_definable {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    GloballySubanalytic (realRootRelation f) := by
  have hbase := (polynomialNonzeroBase_definable f).polynomialPreimage
    (fun i => MvPolynomial.X i.castSucc)
  simp_rw [MvPolynomial.eval_X] at hbase
  exact hbase.inter (globallySubanalytic_polynomial_eq f)

theorem realRootRelation_finite_fibers {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) : {t : ℝ | Fin.snoc p t ∈ realRootRelation f}.Finite := by
  by_cases hp : fiberPolynomial f p = 0
  · have heq : {t : ℝ | Fin.snoc p t ∈ realRootRelation f} = ∅ := by
      ext t
      simp [realRootRelation, polynomialNonzeroBase, hp]
    rw [heq]
    exact finite_empty
  · apply (Polynomial.finite_setOfPred_isRoot hp).subset
    intro t ht
    exact (eval_fiberPolynomial f p t).trans ht.2

/-- Identically zero polynomial fibers are separated before extracting the
finite analytic root graphs. Source: 09-subdivision.tex:158–170. -/
theorem realPolynomialRootGraphs {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Nonempty (FiniteAnalyticGraphs (realRootRelation f)) :=
  finiteAnalyticGraphs (realRootRelation_definable f) (realRootRelation_finite_fibers f)

#print axioms polynomialNonzeroBase_definable
#print axioms realRootRelation_finite_fibers
#print axioms realPolynomialRootGraphs

end Hilbert16.ScalarSubdivision
