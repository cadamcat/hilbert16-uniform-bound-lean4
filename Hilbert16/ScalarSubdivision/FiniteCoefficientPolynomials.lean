import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
/-! # Finite coefficient polynomials and continuous polynomial operations -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

def finiteCoefficientPolynomial {M : ℕ} (c : Fin (M + 1) → ℝ) : Polynomial ℝ :=
  ∑ k, Polynomial.monomial k.val (c k)

theorem finiteCoefficientPolynomial_coeff {M : ℕ} (c : Fin (M + 1) → ℝ)
    (k : Fin (M + 1)) : (finiteCoefficientPolynomial c).coeff k.val = c k := by
  classical
  simp only [finiteCoefficientPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp only [ite_eq_right_iff]
    intro h
    exact (hl (Fin.ext h)).elim
  · simp

theorem finiteCoefficientPolynomial_degree {M : ℕ} (c : Fin (M + 1) → ℝ) :
    (finiteCoefficientPolynomial c).natDegree ≤ M := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)

theorem finiteCoefficientPolynomial_reconstruct {M : ℕ} (P : Polynomial ℝ)
    (hP : P.natDegree ≤ M) :
    finiteCoefficientPolynomial (fun k : Fin (M + 1) => P.coeff k.val) = P := by
  ext k
  by_cases hk : k < M + 1
  · exact finiteCoefficientPolynomial_coeff _ ⟨k, hk⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((finiteCoefficientPolynomial_degree _).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega))]

theorem finiteCoefficientPolynomial_ne_zero {M : ℕ} {c : Fin (M + 1) → ℝ}
    (hc : c ∈ normalizedCoefficientSet M) : finiteCoefficientPolynomial c ≠ 0 := by
  intro hz
  have hcoeff : ∀ k, c k = 0 := fun k => by
    rw [← finiteCoefficientPolynomial_coeff c k, hz, Polynomial.coeff_zero]
  have : (0 : ℝ) = 1 := by simpa only [normalizedCoefficientSet, Set.mem_setOf_eq,
    hcoeff, abs_zero, Finset.sum_const_zero] using hc
  exact zero_ne_one this

def ContinuousPolynomialCoefficients {X : Type*} [TopologicalSpace X]
    (P : X → Polynomial ℂ) : Prop := ∀ k, Continuous (fun x => (P x).coeff k)

namespace ContinuousPolynomialCoefficients

variable {X : Type*} [TopologicalSpace X] {P Q : X → Polynomial ℂ}

theorem constant (P : Polynomial ℂ) : ContinuousPolynomialCoefficients (fun _ : X => P) :=
  fun _ => continuous_const

theorem C {c : X → ℂ} (hc : Continuous c) :
    ContinuousPolynomialCoefficients (fun x => Polynomial.C (c x)) := by
  intro k
  by_cases hk : k = 0
  · simpa only [hk, Polynomial.coeff_C_zero] using hc
  · simpa only [Polynomial.coeff_C, if_neg hk] using (continuous_const : Continuous (fun _ : X => (0 : ℂ)))

theorem sub (hP : ContinuousPolynomialCoefficients P) (hQ : ContinuousPolynomialCoefficients Q) :
    ContinuousPolynomialCoefficients (fun x => P x - Q x) := by
  intro k
  convert (hP k).sub (hQ k) using 1
  funext x
  exact Polynomial.coeff_sub _ _ _

theorem mul (hP : ContinuousPolynomialCoefficients P) (hQ : ContinuousPolynomialCoefficients Q) :
    ContinuousPolynomialCoefficients (fun x => P x * Q x) := by
  intro k
  simpa only [Polynomial.coeff_mul, Pi.mul_apply] using
    continuous_finset_sum (Finset.HasAntidiagonal.antidiagonal k)
      (fun l _ => (hP l.1).mul (hQ l.2))

theorem derivative (hP : ContinuousPolynomialCoefficients P) :
    ContinuousPolynomialCoefficients (fun x => (P x).derivative) := by
  intro k
  convert (hP (k + 1)).mul (continuous_const (y := (k + 1 : ℂ))) using 1
  funext x
  exact Polynomial.coeff_derivative _ _

theorem eval (hP : ContinuousPolynomialCoefficients P) (N : ℕ)
    (hdegree : ∀ x, (P x).natDegree ≤ N) {z : X → ℂ} (hz : Continuous z) :
    Continuous (fun x => (P x).eval (z x)) := by
  have heq (x : X) : (P x).eval (z x) =
      ∑ k ∈ Finset.range (N + 1), (P x).coeff k * z x ^ k := by
    conv_lhs => rw [(P x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hdegree x))]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [heq]
  exact continuous_finset_sum _ (fun k _ => (hP k).mul (hz.pow k))

end ContinuousPolynomialCoefficients

#print axioms finiteCoefficientPolynomial_reconstruct
#print axioms finiteCoefficientPolynomial_ne_zero
#print axioms ContinuousPolynomialCoefficients.eval

end Hilbert16.ScalarSubdivision
