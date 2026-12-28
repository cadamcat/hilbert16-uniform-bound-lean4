import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Basic
/-!
# Top coefficient of a power after adding a monomial
-/

noncomputable section

namespace Hilbert16.MixedLayers

private lemma pow_add_monomial_factor {R : Type*} [CommRing R] {P : Polynomial R}
    (hP : P.coeff 0 = 0) {k : ℕ} (hk : 1 ≤ k) (a : R) :
    ∀ n, 2 ≤ n → ∃ E : Polynomial R,
      (P + Polynomial.monomial k a) ^ n = P ^ n + Polynomial.X ^ k * E ∧ E.coeff 0 = 0 := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      let Q : Polynomial R := P + Polynomial.monomial k a
      let S : Polynomial R := Polynomial.C a
      have hk0 : k ≠ 0 := by omega
      have hM : Polynomial.monomial k a = Polynomial.X ^ k * S := by
        dsimp [S]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.X_pow_mul_C]
      have hQ0 : Q.coeff 0 = 0 := by
        simp [Q, hP, Polynomial.coeff_monomial, hk0]
      by_cases hbase : n + 1 = 2
      · have hn1 : n = 1 := by omega
        subst n
        refine ⟨S * Q + P * S, ?_, ?_⟩
        · change Q ^ 2 = P ^ 2 + Polynomial.X ^ k * (S * Q + P * S)
          rw [show Q = P + Polynomial.monomial k a by rfl, hM]
          ring
        · simp [Polynomial.coeff_add, Polynomial.mul_coeff_zero, hP, hQ0]
      · have hn2 : 2 ≤ n := by omega
        rcases ih hn2 with ⟨E, hE, hE0⟩
        have hPpow0 : (P ^ n).coeff 0 = 0 := by
          cases n with
          | zero => omega
          | succ m =>
              rw [pow_succ, Polynomial.mul_coeff_zero]
              simp [hP]
        refine ⟨P ^ n * S + E * Q, ?_, ?_⟩
        · calc
            Q ^ (n + 1) = (P ^ n + Polynomial.X ^ k * E) * Q := by
              rw [pow_succ, hE]
            _ = P ^ (n + 1) + Polynomial.X ^ k * (P ^ n * S + E * Q) := by
              rw [pow_succ]
              rw [show Q = P + Polynomial.monomial k a by rfl, hM]
              ring
        · simp [Polynomial.coeff_add, Polynomial.mul_coeff_zero, hPpow0, hE0, hQ0]

/- Proof sketch. Handle `i = 0` and `i = 1` directly. For `i ≥ 2`, write the monomial as
`X^k * C a` and inductively factor `(P + monomial k a)^i = P^i + X^k * E`. At exponent `2`,
the factor is `C a * (P + monomial k a) + P * C a`, whose constant coefficient vanishes.
At each successor exponent the new factor is `P^i * C a + E * (P + monomial k a)`, also with
zero constant coefficient. Hence the correction contributes zero to the coefficient at `k`. -/
/-- Adding `a u^k` to a polynomial without constant term changes the degree-`k`
coefficient of its `i`-th power only for `i = 1`. -/
theorem coeff_pow_add_monomial {R : Type*} [CommRing R] {P : Polynomial R} (hP : P.coeff 0 = 0)
    {k : ℕ} (hk : 1 ≤ k) (a : R) (i : ℕ) :
    ((P + Polynomial.monomial k a) ^ i).coeff k = (P ^ i).coeff k + if i = 1 then a else 0 := by
  by_cases hi0 : i = 0
  · subst i
    simp [Polynomial.coeff_one]
  by_cases hi1 : i = 1
  · subst i
    simp [Polynomial.coeff_add]
  have hi2 : 2 ≤ i := by omega
  rcases pow_add_monomial_factor hP hk a i hi2 with ⟨E, hE, hE0⟩
  rw [hE, Polynomial.coeff_add]
  have hX : (Polynomial.X ^ k * E).coeff k = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp [hE0]
  rw [hX]
  simp [hi1]

end Hilbert16.MixedLayers
