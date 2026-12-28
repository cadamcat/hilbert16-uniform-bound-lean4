import Hilbert16.ScalarSubdivision.FiniteCoefficientPolynomials
import Hilbert16.ScalarSubdivision.PolynomialJetDrop
import Hilbert16.ScalarSubdivision.RationalJetContinuity
/-! # Compact coefficient bounds for the inner polynomial -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

def innerMonicPolynomial {n : ℕ} (c : Fin (n + 1) → ℝ) : Polynomial ℂ :=
  Polynomial.X ^ (n + 1) + finiteComplexCoefficientPolynomial c

theorem innerMonicPolynomial_degree {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (innerMonicPolynomial c).natDegree ≤ n + 1 := by
  change (Polynomial.X ^ (n + 1) + finiteComplexCoefficientPolynomial c).natDegree ≤ n + 1
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((finiteComplexCoefficientPolynomial_degree c).trans (Nat.le_succ n)))

theorem innerMonicPolynomial_top {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (innerMonicPolynomial c).coeff (n + 1) = 1 := by
  have hlow : (finiteComplexCoefficientPolynomial c).natDegree < n + 1 :=
    (finiteComplexCoefficientPolynomial_degree c).trans_lt (Nat.lt_succ_self n)
  rw [innerMonicPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
    Polynomial.coeff_eq_zero_of_natDegree_lt hlow, add_zero]

theorem innerMonicPolynomial_lower_coeff {n : ℕ} (c : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : (innerMonicPolynomial c).coeff j.val = (c j : ℂ) := by
  have hj : j.val ≠ n + 1 := ne_of_lt j.isLt
  simp only [innerMonicPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    if_neg hj, zero_add, finiteComplexCoefficientPolynomial, Polynomial.coeff_map,
    finiteCoefficientPolynomial_coeff]
  rfl

theorem innerMonicPolynomial_coefficients_continuous (n : ℕ) :
    ContinuousPolynomialCoefficients (fun c : Fin (n + 1) → ℝ => innerMonicPolynomial c) := by
  intro k
  simp only [innerMonicPolynomial, Polynomial.coeff_add]
  exact continuous_const.add (finiteComplexCoefficientPolynomial_coefficients_continuous n k)

def centeredCoefficientSet (n : ℕ) (B κ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  Metric.closedBall 0 B ∩ {c | c (Fin.last n) = 0 ∧ κ ≤ ∑ j, |c j|}

theorem centeredCoefficientSet_isCompact (n : ℕ) (B κ : ℝ) :
    IsCompact (centeredCoefficientSet n B κ) := by
  have hsum : Continuous (fun c : Fin (n + 1) → ℝ => ∑ j, |c j|) :=
    continuous_finset_sum _ (fun j _ => (continuous_apply j).abs)
  exact (isCompact_closedBall (0 : Fin (n + 1) → ℝ) B).inter_right
    ((isClosed_eq (continuous_apply (Fin.last n)) continuous_const).inter
      (isClosed_le continuous_const hsum))

theorem innerMonicPolynomial_ne_top {n : ℕ} {B κ : ℝ} (hκ : 0 < κ)
    {c : Fin (n + 1) → ℝ} (hc : c ∈ centeredCoefficientSet n B κ) :
    innerMonicPolynomial c ≠ Polynomial.X ^ (n + 1) := by
  intro heq
  have hzero (j : Fin (n + 1)) : c j = 0 := by
    have h := congrArg (fun P : Polynomial ℂ => P.coeff j.val) heq
    rw [innerMonicPolynomial_lower_coeff, Polynomial.coeff_X_pow,
      if_neg (ne_of_lt j.isLt)] at h
    exact_mod_cast h
  have hsum := hc.2.2
  simp only [hzero, abs_zero, Finset.sum_const_zero] at hsum
  linarith

/-- On the compact inner coefficient set, the missing next coefficient
and a positive lower coefficient size force a uniform lower jet order.
The bound is fixed before perturbations and state cutoffs are chosen.
Source: 09-subdivision.tex:487–508. -/
theorem inner_polynomial_jet_lower_bound (n : ℕ) (B κ H : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ d ∈ centeredCoefficientSet n B κ,
      ∀ t ∈ Icc (-H) H,
        c ≤ ∑ j ∈ Finset.range (n + 1),
          ‖iteratedDeriv j (fun w => (innerMonicPolynomial d).eval w) (t : ℂ)‖ := by
  obtain ⟨c, hc, hbound⟩ := compact_centered_polynomial_jet_lower_bound
    ((centeredCoefficientSet_isCompact n B κ).prod (isCompact_Icc (a := -H) (b := H)))
    ((innerMonicPolynomial_coefficients_continuous n).comp continuous_fst) n
    (fun x => innerMonicPolynomial_degree x.1)
    (fun x _ => innerMonicPolynomial_top x.1)
    (fun x hx => by
      simpa only [Fin.val_last, hx.1.2.1, Complex.ofReal_zero] using
        innerMonicPolynomial_lower_coeff x.1 (Fin.last n))
    (fun x hx => innerMonicPolynomial_ne_top hκ hx.1)
    (Complex.continuous_ofReal.comp continuous_snd)
  exact ⟨c, hc, fun d hd t ht => hbound (d, t) ⟨hd, ht⟩⟩

#print axioms innerMonicPolynomial_degree
#print axioms innerMonicPolynomial_top
#print axioms innerMonicPolynomial_lower_coeff
#print axioms innerMonicPolynomial_coefficients_continuous
#print axioms centeredCoefficientSet_isCompact
#print axioms innerMonicPolynomial_ne_top
#print axioms inner_polynomial_jet_lower_bound

end Hilbert16.ScalarSubdivision
