import Mathlib.Algebra.Polynomial.BigOperators
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.PhysicalCharts
/-! # Rational fields in the physical component charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem natDegree_eval₂_le_totalDegree {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin n → Polynomial ℝ) (hg : ∀ i, (g i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C g f).natDegree ≤ f.totalDegree := by
  classical
  have hexpand : MvPolynomial.eval₂ Polynomial.C g f =
      ∑ m ∈ f.support, Polynomial.C (f.coeff m) *
        m.prod (fun i e => g i ^ e) := by
    change (MvPolynomial.eval₂Hom Polynomial.C g) f = _
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, MvPolynomial.eval₂Hom_monomial]
  rw [hexpand]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hprod : (m.prod (fun i e => g i ^ e)).natDegree ≤ m.sum (fun _ e => e) := by
    change (∏ i ∈ m.support, g i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))
  exact (Polynomial.natDegree_mul_le.trans (by simpa using hprod)).trans
    (MvPolynomial.le_totalDegree hm)

def statePolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (t : ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (Fin.append (fun i => Polynomial.C (p i)) ![Polynomial.C t, Polynomial.X]) f

theorem eval_statePolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (t z : ℝ) :
    (statePolynomial f p t).eval z = MvPolynomial.eval (Fin.append p ![t, z]) f := by
  change (Polynomial.evalRingHom z) (MvPolynomial.eval₂ Polynomial.C _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  have hg : (Polynomial.evalRingHom z) ∘
      Fin.append (fun i => Polynomial.C (p i)) ![Polynomial.C t, Polynomial.X] =
      Fin.append p ![t, z] := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · fin_cases j <;> simp
  rw [hc, hg, MvPolynomial.eval₂_id]

theorem natDegree_statePolynomial_le {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (t : ℝ) :
    (statePolynomial f p t).natDegree ≤ f.totalDegree := by
  apply natDegree_eval₂_le_totalDegree
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · fin_cases j <;> simp

/-- In the horizontal chart the numerator and denominator have degrees
bounded independently of the coefficient parameters and clock value.
Source: 09-subdivision.tex:148–158. -/
theorem horizontalScalar_rational {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (q : Plane) :
    horizontalScalar A p q = q.1 *
      (statePolynomial A.second p (q.1 - 2)).eval q.2 /
      (statePolynomial A.first p (q.1 - 2)).eval q.2 := by
  simp only [eval_statePolynomial, horizontalScalar, A.evaluation, planeCoordinates]

#print axioms natDegree_eval₂_le_totalDegree
#print axioms horizontalScalar_rational

def swappedStatePolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (t : ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (Fin.append (fun i => Polynomial.C (p i)) ![Polynomial.X, Polynomial.C t]) f

theorem eval_swappedStatePolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (t z : ℝ) :
    (swappedStatePolynomial f p t).eval z = MvPolynomial.eval (Fin.append p ![z, t]) f := by
  change (Polynomial.evalRingHom z) (MvPolynomial.eval₂ Polynomial.C _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  have hg : (Polynomial.evalRingHom z) ∘
      Fin.append (fun i => Polynomial.C (p i)) ![Polynomial.X, Polynomial.C t] =
      Fin.append p ![z, t] := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · fin_cases j <;> simp
  rw [hc, hg, MvPolynomial.eval₂_id]

theorem natDegree_swappedStatePolynomial_le {a : ℕ}
    (f : MvPolynomial (Fin (a + 2)) ℝ) (p : Space a) (t : ℝ) :
    (swappedStatePolynomial f p t).natDegree ≤ f.totalDegree := by
  apply natDegree_eval₂_le_totalDegree
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · fin_cases j <;> simp

theorem verticalScalar_rational {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (q : Plane) :
    verticalScalar A p q = q.1 *
      (swappedStatePolynomial A.first p (q.1 - 2)).eval q.2 /
      (swappedStatePolynomial A.second p (q.1 - 2)).eval q.2 := by
  simp only [eval_swappedStatePolynomial, verticalScalar, A.evaluation, planeCoordinates]

theorem horizontalPiece_denominator_ne {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ (horizontalPiece A).region) :
    (statePolynomial A.first p z.1).eval z.2 ≠ 0 := by
  simpa only [eval_statePolynomial, planeCoordinates] using hz.2

theorem verticalPiece_denominator_ne {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ (verticalPiece A).region) :
    (swappedStatePolynomial A.second p z.2).eval z.1 ≠ 0 := by
  simpa only [eval_swappedStatePolynomial, planeCoordinates] using hz.2

#print axioms verticalScalar_rational
#print axioms horizontalPiece_denominator_ne
#print axioms verticalPiece_denominator_ne

end Hilbert16.ScalarSubdivision
