import Hilbert16.ScalarSubdivision.FiniteCoefficientPolynomials
import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
/-! # Continuous bounded-degree numerators for rational jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem ContinuousPolynomialCoefficients.comp {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {P : X → Polynomial ℂ}
    (hP : ContinuousPolynomialCoefficients P) {f : Y → X} (hf : Continuous f) :
    ContinuousPolynomialCoefficients (fun y => P (f y)) :=
  fun k => (hP k).comp hf

theorem rationalJetNumerator_degree (P Q : Polynomial ℂ) {M q : ℕ}
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ q) (k : ℕ) :
    (rationalJetNumerator P Q k).natDegree ≤ M + k * q := by
  induction k with
  | zero => simpa only [rationalJetNumerator, Nat.zero_mul, Nat.add_zero] using hP
  | succ k ih =>
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add ((Polynomial.natDegree_derivative_le _).trans
          ((Nat.sub_le _ _).trans ih)) hQ).trans_eq (by simp [Nat.add_mul, Nat.add_assoc]))
    · exact (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans ih)
          ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hQ))).trans_eq
            (by simp [Nat.add_mul, Nat.add_assoc]))

theorem ContinuousPolynomialCoefficients.rationalJetNumerator
    {X : Type*} [TopologicalSpace X] {P Q : X → Polynomial ℂ}
    (hP : ContinuousPolynomialCoefficients P) (hQ : ContinuousPolynomialCoefficients Q) (k : ℕ) :
    ContinuousPolynomialCoefficients (fun x => rationalJetNumerator (P x) (Q x) k) := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    exact (ih.derivative.mul hQ).sub
      (((ContinuousPolynomialCoefficients.constant (Polynomial.C (k + 1 : ℂ))).mul ih).mul hQ.derivative)

theorem inversePolePolynomial_degree {q : ℕ} (u : Fin q → ℂ) :
    (inversePolePolynomial u).natDegree ≤ q := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    ∑ k : Fin q, (1 - Polynomial.C (u k) * Polynomial.X).natDegree ≤ ∑ _ : Fin q, 1 := by
      apply Finset.sum_le_sum
      intro k _
      apply (Polynomial.natDegree_sub_le _ _).trans
      exact max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    _ = q := by simp

theorem inversePolePolynomial_coefficients_continuous (q : ℕ) :
    ContinuousPolynomialCoefficients (fun u : Fin q → ℂ => inversePolePolynomial u) := by
  classical
  have hprod (s : Finset (Fin q)) : ContinuousPolynomialCoefficients
      (fun u : Fin q → ℂ => ∏ k ∈ s, (1 - Polynomial.C (u k) * Polynomial.X)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using ContinuousPolynomialCoefficients.constant 1
    | @insert k s hk ih =>
      simp only [Finset.prod_insert hk]
      exact ((ContinuousPolynomialCoefficients.constant 1).sub
        ((ContinuousPolynomialCoefficients.C (continuous_apply k)).mul
          (ContinuousPolynomialCoefficients.constant Polynomial.X))).mul ih
  exact hprod Finset.univ

def finiteComplexCoefficientPolynomial {M : ℕ} (c : Fin (M + 1) → ℝ) : Polynomial ℂ :=
  (finiteCoefficientPolynomial c).map Complex.ofRealHom

theorem finiteComplexCoefficientPolynomial_degree {M : ℕ} (c : Fin (M + 1) → ℝ) :
    (finiteComplexCoefficientPolynomial c).natDegree ≤ M :=
  Polynomial.natDegree_map_le.trans (finiteCoefficientPolynomial_degree c)

theorem finiteComplexCoefficientPolynomial_ne_zero {M : ℕ} {c : Fin (M + 1) → ℝ}
    (hc : c ∈ normalizedCoefficientSet M) : finiteComplexCoefficientPolynomial c ≠ 0 :=
  (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr (finiteCoefficientPolynomial_ne_zero hc)

theorem finiteComplexCoefficientPolynomial_coefficients_continuous (M : ℕ) :
    ContinuousPolynomialCoefficients (fun c : Fin (M + 1) → ℝ => finiteComplexCoefficientPolynomial c) := by
  intro k
  by_cases hk : k < M + 1
  · have heq (c : Fin (M + 1) → ℝ) :
        (finiteComplexCoefficientPolynomial c).coeff k = (c ⟨k, hk⟩ : ℂ) := by
      simp only [finiteComplexCoefficientPolynomial, Polynomial.coeff_map]
      rw [finiteCoefficientPolynomial_coeff c ⟨k, hk⟩]
      rfl
    simp_rw [heq]
    exact Complex.continuous_ofReal.comp (continuous_apply (⟨k, hk⟩ : Fin (M + 1)))
  · have heq (c : Fin (M + 1) → ℝ) : (finiteComplexCoefficientPolynomial c).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((finiteComplexCoefficientPolynomial_degree c).trans_lt (by omega))
    simp_rw [heq]
    exact continuous_const

#print axioms rationalJetNumerator_degree
#print axioms ContinuousPolynomialCoefficients.rationalJetNumerator
#print axioms inversePolePolynomial_coefficients_continuous
#print axioms finiteComplexCoefficientPolynomial_ne_zero
#print axioms finiteComplexCoefficientPolynomial_coefficients_continuous

end Hilbert16.ScalarSubdivision
