import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.PolynomialFamilyEvaluation
/-! # Real polynomial numerators for every rational state jet -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Preparation
open scoped Topology

def realRationalJetNumerator (N D : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => N
  | k + 1 => (realRationalJetNumerator N D k).derivative * D -
      Polynomial.C (k + 1 : ℝ) * realRationalJetNumerator N D k * D.derivative

/-- Each rational state jet is a quotient of a finite polynomial
coefficient expression by a power of the original denominator.
Source: 09-subdivision.tex:331–340,355–419. -/
theorem real_rational_jet_formula (N D : Polynomial ℝ) (k : ℕ) (z : ℝ)
    (hz : D.eval z ≠ 0) :
    iteratedDeriv k (fun t : ℝ => N.eval t / D.eval t) z =
      (realRationalJetNumerator N D k).eval z / D.eval z ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp only [iteratedDeriv_zero, realRationalJetNumerator, zero_add, pow_one]
  | succ k ih =>
    let T := realRationalJetNumerator N D k
    have hregular : ∀ᶠ t in 𝓝 z, D.eval t ≠ 0 :=
      D.continuous.continuousAt.eventually_ne hz
    have heq : iteratedDeriv k (fun t : ℝ => N.eval t / D.eval t) =ᶠ[𝓝 z]
        (fun t => T.eval t / D.eval t ^ (k + 1)) := by
      filter_upwards [hregular] with t ht
      exact ih t ht
    have hd := (T.hasDerivAt z).fun_div ((D.hasDerivAt z).fun_pow (k + 1))
      (pow_ne_zero _ hz)
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]
    change ((T.derivative.eval z * D.eval z ^ (k + 1) -
      T.eval z * ((k + 1 : ℕ) * D.eval z ^ ((k + 1) - 1) * D.derivative.eval z)) /
      (D.eval z ^ (k + 1)) ^ 2) = _
    simp only [realRationalJetNumerator, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    change _ = (T.derivative.eval z * D.eval z -
      (k + 1 : ℝ) * T.eval z * D.derivative.eval z) / D.eval z ^ (k + 1 + 1)
    simp only [pow_succ]
    field_simp

theorem realRationalJetNumerator_degree (N D : Polynomial ℝ) {M q : ℕ}
    (hN : N.natDegree ≤ M) (hD : D.natDegree ≤ q) (k : ℕ) :
    (realRationalJetNumerator N D k).natDegree ≤ M + k * q := by
  induction k with
  | zero => simpa only [realRationalJetNumerator, Nat.zero_mul, Nat.add_zero] using hN
  | succ k ih =>
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add ((Polynomial.natDegree_derivative_le _).trans
          ((Nat.sub_le _ _).trans ih)) hD).trans_eq (by simp [Nat.add_mul, Nat.add_assoc]))
    · exact (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans ih)
          ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hD))).trans_eq
            (by simp [Nat.add_mul, Nat.add_assoc]))

theorem DefinablePolynomialFamily.realRationalJetNumerator {n : ℕ}
    {C : Set (Space n)} {N D : Space n → Polynomial ℝ} (hC : GloballySubanalytic C)
    (hN : DefinablePolynomialFamily C N) (hD : DefinablePolynomialFamily C D) (k : ℕ) :
    DefinablePolynomialFamily C (fun v => realRationalJetNumerator (N v) (D v) k) := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    exact (ih.derivative.mul hC hD).sub
      (((DefinablePolynomialFamily.constant hC (Polynomial.C (k + 1 : ℝ))).mul hC ih).mul hC hD.derivative)

#print axioms real_rational_jet_formula
#print axioms realRationalJetNumerator_degree
#print axioms DefinablePolynomialFamily.realRationalJetNumerator

end Hilbert16.ScalarSubdivision
