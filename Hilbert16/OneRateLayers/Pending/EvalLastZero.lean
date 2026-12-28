import Hilbert16.OneRateLayers.FormalBasics
/-!
# Fast-free coefficients of a last-variable substitution vanish
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open MvPolynomial

/- Proof sketch. As in `eval₂_lastSubst_coeff_congr`, the image of
`monomial ν c` is `C c * X^(ν_f) * T ^ ν (Fin.last n)` with `ν_f ≠ 0` on some fast
variable `i`; every monomial of that product is `ν_f + b` (`support_mul`), whose
`castSucc i` coordinate is positive, while `m (castSucc i) = 0`. Sum over the
support of `W`. -/
private lemma lastSubst_castSucc {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ) (i : Fin n) :
    lastSubst T (Fin.castSucc i) = X (Fin.castSucc i) := by
  dsimp [lastSubst]
  split_ifs with h
  · exact congr_arg X (Fin.ext rfl)
  · exact (h i.isLt).elim

private lemma eval₂_lastSubst_monomial_coeff_eq_zero {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) (m : Fin (n + 1) →₀ ℕ)
    (i : Fin n) (hν : ν (Fin.castSucc i) ≠ 0)
    (hm : m (Fin.castSucc i) = 0) :
    (eval₂Hom C (lastSubst T) (monomial ν c)).coeff m = 0 := by
  let k : Fin (n + 1) := Fin.castSucc i
  let e : ℕ := ν k
  have hle : Finsupp.single k e ≤ ν := Finsupp.single_le_iff.mpr le_rfl
  have hdec : ν = Finsupp.single k e + (ν - Finsupp.single k e) := (add_tsub_cancel_of_le hle).symm
  have hmono : monomial ν c = X k ^ e * monomial (ν - Finsupp.single k e) c := by
    conv_lhs => rw [hdec]
    exact monomial_single_add
  rw [hmono, map_mul, map_pow, eval₂Hom_X', lastSubst_castSucc, X_pow_eq_monomial]
  rw [coeff_monomial_mul']
  split_ifs with hle_m
  · have he_le : e ≤ m k := Finsupp.single_le_iff.mp hle_m
    have hm_zero : m k = 0 := hm
    have he_zero : e = 0 := Nat.le_zero.mp (hm_zero ▸ he_le)
    exact (hν he_zero).elim
  · rfl

/-- If every monomial of `W` has a fast factor, the coefficients of the
substituted polynomial with no fast factor vanish. -/
theorem eval₂_lastSubst_coeff_eq_zero {n : ℕ} (W T : MvPolynomial (Fin (n + 1)) ℂ)
    (m : Fin (n + 1) →₀ ℕ) (hW : ∀ ν ∈ W.support, ∃ i : Fin n, ν (Fin.castSucc i) ≠ 0)
    (hm : ∀ i : Fin n, m (Fin.castSucc i) = 0) :
    (eval₂Hom C (lastSubst T) W).coeff m = 0 := by
  rw [W.as_sum, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro ν hν
  obtain ⟨i, hi⟩ := hW ν hν
  exact eval₂_lastSubst_monomial_coeff_eq_zero T ν (W.coeff ν) m i hi (hm i)

end Hilbert16.OneRateLayers
