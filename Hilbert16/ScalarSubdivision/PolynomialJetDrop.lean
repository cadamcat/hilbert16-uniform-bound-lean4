import Hilbert16.ScalarSubdivision.CompactRationalJets
import Hilbert16.ScalarSubdivision.FiniteCoefficientPolynomials
import Hilbert16.ScalarSubdivision.RationalJetNonvanishing
/-! # The missing next coefficient forces a lower jet order -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

/-- A monic degree-at-most `n + 1` polynomial with all lower jets zero is
the corresponding pure power about that point.
Source: 09-subdivision.tex:499–506. -/
theorem polynomial_eq_shifted_power_of_jets_zero (n : ℕ) (P : Polynomial ℂ) (z : ℂ)
    (hdegree : P.natDegree ≤ n + 1) (hmonic : P.coeff (n + 1) = 1)
    (hjets : ∀ j ≤ n, iteratedDeriv j (fun w => P.eval w) z = 0) :
    P = (Polynomial.X - Polynomial.C z) ^ (n + 1) := by
  have hdegree_eq : P.natDegree = n + 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdegree (hmonic ▸ one_ne_zero)
  have htaylor : Polynomial.taylor z P = Polynomial.X ^ (n + 1) := by
    ext k
    by_cases hk : k = n + 1
    · subst k
      rw [← hdegree_eq, Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff,
        hdegree_eq, hmonic, Polynomial.coeff_X_pow_self]
    · by_cases hkn : k < n + 1
      · rw [Polynomial.coeff_X_pow, if_neg hk, Polynomial.taylor_coeff]
        have hderiv : (Polynomial.derivative^[k] P).eval z = 0 := by
          have h := hjets k (by omega)
          rw [iteratedDeriv_eval] at h
          exact h
        have hfactor := congr_fun
          (Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := k)) P
        dsimp at hfactor
        rw [← hfactor, Polynomial.eval_smul, nsmul_eq_mul] at hderiv
        exact (mul_eq_zero.mp hderiv).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_taylor P z).trans_lt (by omega)),
          Polynomial.coeff_X_pow, if_neg hk]
  have hback := congrArg (Polynomial.taylor (-z)) htaylor
  simpa only [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
    Polynomial.taylor_X_pow, Polynomial.C_neg, sub_eq_add_neg] using hback

/-- A missing next-to-leading coefficient excludes a full-order multiple
zero unless every lower coefficient vanishes.
Source: 09-subdivision.tex:499–506. -/
theorem centered_polynomial_lower_jet_nonvanishing (n : ℕ) (P : Polynomial ℂ) (z : ℂ)
    (hdegree : P.natDegree ≤ n + 1) (hmonic : P.coeff (n + 1) = 1)
    (hmissing : P.coeff n = 0) (hnontrivial : P ≠ Polynomial.X ^ (n + 1)) :
    ∃ j ∈ Finset.range (n + 1), iteratedDeriv j (fun w => P.eval w) z ≠ 0 := by
  by_contra! hjets
  have hpower := polynomial_eq_shifted_power_of_jets_zero n P z hdegree hmonic
    (fun j hj => hjets j (Finset.mem_range.mpr (by omega)))
  have hcoeff := hmissing
  rw [hpower, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow] at hcoeff
  simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right] at hcoeff
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hz : z = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hn)
  apply hnontrivial
  simpa only [hz, Polynomial.C_0, sub_zero] using hpower

/-- Compact centered coefficient families excluding the pure top power
have a uniform positive lower sum of jets of strictly smaller order.
Source: 09-subdivision.tex:499–508. -/
theorem compact_centered_polynomial_jet_lower_bound
    {X : Type*} [TopologicalSpace X] {P : X → Polynomial ℂ} {K : Set X}
    (hK : IsCompact K) (hP : ContinuousPolynomialCoefficients P) (n : ℕ)
    (hdegree : ∀ x, (P x).natDegree ≤ n + 1)
    (hmonic : ∀ x ∈ K, (P x).coeff (n + 1) = 1)
    (hmissing : ∀ x ∈ K, (P x).coeff n = 0)
    (hnontrivial : ∀ x ∈ K, P x ≠ Polynomial.X ^ (n + 1))
    {z : X → ℂ} (hz : Continuous z) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c ≤ ∑ j ∈ Finset.range (n + 1),
        ‖iteratedDeriv j (fun w => (P x).eval w) (z x)‖ := by
  have hcoeff (j : ℕ) : ContinuousPolynomialCoefficients
      (fun x => Polynomial.derivative^[j] (P x)) := by
    induction j with
    | zero => exact hP
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using ih.derivative
  have hdeg (j : ℕ) (x : X) : (Polynomial.derivative^[j] (P x)).natDegree ≤ n + 1 := by
    induction j with
    | zero => exact hdegree x
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
  let J : X → ℝ := fun x => ∑ j ∈ Finset.range (n + 1),
    ‖iteratedDeriv j (fun w => (P x).eval w) (z x)‖
  have hcontinuous : Continuous J := by
    apply continuous_finset_sum
    intro j _
    simp_rw [iteratedDeriv_eval]
    exact ((hcoeff j).eval (n + 1) (hdeg j) hz).norm
  have hpositive (x : X) (hx : x ∈ K) : 0 < J x := by
    obtain ⟨j, hj, hjet⟩ := centered_polynomial_lower_jet_nonvanishing n (P x) (z x)
      (hdegree x) (hmonic x hx) (hmissing x hx) (hnontrivial x hx)
    exact (norm_pos_iff.mpr hjet).trans_le
      (Finset.single_le_sum (fun k _ => norm_nonneg
        (iteratedDeriv k (fun w => (P x).eval w) (z x))) hj)
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcontinuous.continuousOn
    exact ⟨J x, hpositive x hx, fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

#print axioms polynomial_eq_shifted_power_of_jets_zero
#print axioms centered_polynomial_lower_jet_nonvanishing
#print axioms compact_centered_polynomial_jet_lower_bound

end Hilbert16.ScalarSubdivision
