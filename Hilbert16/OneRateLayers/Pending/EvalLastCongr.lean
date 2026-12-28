import Hilbert16.OneRateLayers.FormalBasics
/-!
# Lower-order dependence of a last-variable substitution
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open MvPolynomial

private def fastDegree {n : ℕ} (a : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin n, a (Fin.castSucc i)

private theorem fastDegree_add {n : ℕ} (a b : Fin (n + 1) →₀ ℕ) :
    fastDegree (a + b) = fastDegree a + fastDegree b := by
  simp [fastDegree, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem fastDegree_mono {n : ℕ} {a b : Fin (n + 1) →₀ ℕ} (h : a ≤ b) :
    fastDegree a ≤ fastDegree b := by
  unfold fastDegree
  apply Finset.sum_le_sum
  intro i hi
  exact h (Fin.castSucc i)

private theorem coeff_pow_congr {n : ℕ} (T T' : MvPolynomial (Fin (n + 1)) ℂ)
    (m : Fin (n + 1) →₀ ℕ)
    (hT : ∀ a : Fin (n + 1) →₀ ℕ, a ≤ m → fastDegree a < fastDegree m →
      T.coeff a = T'.coeff a) :
    ∀ k (a : Fin (n + 1) →₀ ℕ), a ≤ m → fastDegree a < fastDegree m →
      (T ^ k).coeff a = (T' ^ k).coeff a := by
  classical
  intro k
  induction k with
  | zero =>
      intro a ha hdeg
      simp
  | succ k ih =>
      intro a ha hdeg
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpadd : p.1 + p.2 = a := Finset.mem_antidiagonal.mp hp
      have hp1 : p.1 ≤ a := by
        rw [← hpadd]
        exact le_add_right le_rfl
      have hp2 : p.2 ≤ a := by
        rw [← hpadd]
        exact le_add_left le_rfl
      have hp1m : p.1 ≤ m := hp1.trans ha
      have hp2m : p.2 ≤ m := hp2.trans ha
      have hp1deg : fastDegree p.1 < fastDegree m :=
        (fastDegree_mono hp1).trans_lt hdeg
      have hp2deg : fastDegree p.2 < fastDegree m :=
        (fastDegree_mono hp2).trans_lt hdeg
      rw [ih p.1 hp1m hp1deg, hT p.2 hp2m hp2deg]

private theorem eval₂_lastSubst_monomial {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    (eval₂Hom C (lastSubst T) (monomial ν c)) =
      monomial (ν.erase (Fin.last n)) c * T ^ ν (Fin.last n) := by
  classical
  let f := ν.erase (Fin.last n)
  have hmon : monomial f c =
      C c * ∏ i : Fin n, X (Fin.castSucc i) ^ ν (Fin.castSucc i) := by
    rw [monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => X i ^ e) (by intro i; simp)]
    rw [Fin.prod_univ_castSucc]
    simp [f, Fin.castSucc_ne_last]
  calc
    (eval₂Hom C (lastSubst T) (monomial ν c)) =
        C c * (∏ i : Fin n, X (Fin.castSucc i) ^ ν (Fin.castSucc i)) *
          T ^ ν (Fin.last n) := by
      rw [coe_eval₂Hom, eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => lastSubst T i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp [lastSubst]
      ac_rfl
    _ = monomial f c * T ^ ν (Fin.last n) := by
      rw [← hmon]

/- Proof sketch. Write `W = ∑ ν ∈ W.support, monomial ν (W.coeff ν)`. By
`eval₂_monomial`, `Finsupp.prod_fintype` and `Fin.prod_univ_castSucc`, the image of
`monomial ν c` is `C c * X^(ν restricted to the fast variables) * T ^ ν (Fin.last n)`
(note `lastSubst T i = X i` for `i.val < n`). By `coeff_mul` / `coeff_X_pow_mul'`
style shifting, its `m`-coefficient is `c * (T ^ k).coeff (m - ν_f)` if `ν_f ≤ m` and
`0` otherwise, where `ν_f` has a nonzero fast coordinate (`hW`). Every `a ≤ m - ν_f`
has `a ≤ m` and strictly smaller fast degree; by induction on `k` with `coeff_mul`
(antidiagonal summands are `≤` the index) `(T ^ k).coeff (m - ν_f)` only uses such
coefficients of `T`, where `T` and `T'` agree. -/
/-- A coefficient of the substitution of `T` for the last variable in a
polynomial all of whose monomials have a fast factor depends only on the
coefficients of `T` below it with strictly smaller fast degree. -/
theorem eval₂_lastSubst_coeff_congr {n : ℕ} (W T T' : MvPolynomial (Fin (n + 1)) ℂ)
    (m : Fin (n + 1) →₀ ℕ) (hW : ∀ ν ∈ W.support, ∃ i : Fin n, ν (Fin.castSucc i) ≠ 0)
    (hT : ∀ a : Fin (n + 1) →₀ ℕ, a ≤ m →
      (∑ i : Fin n, a (Fin.castSucc i)) < (∑ i : Fin n, m (Fin.castSucc i)) →
        T.coeff a = T'.coeff a) :
    (eval₂Hom C (lastSubst T) W).coeff m = (eval₂Hom C (lastSubst T') W).coeff m := by
  classical
  rw [W.as_sum, map_sum, coeff_sum, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  obtain ⟨i, hi⟩ := hW ν hν
  let f := ν.erase (Fin.last n)
  have hfast : fastDegree f ≠ 0 := by
    have hfi : f (Fin.castSucc i) ≠ 0 := by
      simpa [f, Finsupp.erase_ne (Fin.castSucc_ne_last i)] using hi
    have hle : f (Fin.castSucc i) ≤ fastDegree f := by
      unfold fastDegree
      exact Finset.single_le_sum (f := fun j : Fin n => f (Fin.castSucc j))
        (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    omega
  by_cases hf : f ≤ m
  · have hmf : (m - f) + f = m := tsub_add_cancel_of_le hf
    have hdegEq : fastDegree (m - f) + fastDegree f = fastDegree m := by
      rw [← fastDegree_add, hmf]
    have hdeg : fastDegree (m - f) < fastDegree m := by omega
    have hpow := coeff_pow_congr T T' m hT (ν (Fin.last n)) (m - f)
      tsub_le_self (by simpa [fastDegree] using hdeg)
    rw [eval₂_lastSubst_monomial, eval₂_lastSubst_monomial,
      coeff_monomial_mul', coeff_monomial_mul']
    simp [f, hf, hpow]
  · rw [eval₂_lastSubst_monomial, eval₂_lastSubst_monomial,
      coeff_monomial_mul', coeff_monomial_mul']
    simp [f, hf]

end Hilbert16.OneRateLayers
