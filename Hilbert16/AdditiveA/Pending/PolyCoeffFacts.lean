import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Derivative
/-! # Low coefficients of powers of polynomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Polynomial

private lemma coeff_pow_congr {K : Type*} [CommRing K] (P Q : K[X]) :
    ∀ (k m : ℕ), (∀ n ≤ m, P.coeff n = Q.coeff n) →
      (P ^ k).coeff m = (Q ^ k).coeff m := by
  intro k
  induction k with
  | zero =>
      intro m h
      simp
  | succ k ih =>
      intro m h
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hle₁ : x.1 ≤ m := by omega
      have hle₂ : x.2 ≤ m := by omega
      rw [ih x.1 (fun n hn => h n (by omega)), h x.2 hle₂]

private lemma coeff_comp_C_mul_X {K : Type*} [CommRing K] (P : K[X]) (l : K) (m : ℕ) :
    (P.comp (Polynomial.C l * Polynomial.X)).coeff m = P.coeff m * l ^ m := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [Polynomial.add_comp, Polynomial.coeff_add, hP, hQ]
      ring
  | monomial n a =>
      have hpoly :
          Polynomial.C a * (Polynomial.C l * Polynomial.X) ^ n =
            Polynomial.monomial n (a * l ^ n) := by
        calc
          Polynomial.C a * (Polynomial.C l * Polynomial.X) ^ n =
              Polynomial.C a * (Polynomial.C (l ^ n) * Polynomial.X ^ n) := by
                rw [mul_pow, Polynomial.C_pow]
          _ = (Polynomial.C a * Polynomial.C (l ^ n)) * Polynomial.X ^ n := by ring
          _ = Polynomial.C (a * l ^ n) * Polynomial.X ^ n := by rw [Polynomial.C_mul]
          _ = Polynomial.monomial n (a * l ^ n) := Polynomial.C_mul_X_pow_eq_monomial
      rw [Polynomial.monomial_comp, hpoly]
      rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs with h
      · subst m
        rfl
      · simp

/- Proof sketch. (i) Write `E = C c * X ^ m`. By `add_pow`,
`(P + E) ^ k - P ^ k = Σ_{i ≥ 1} binom k i * E ^ i * P ^ (k - i)`. Since `X ∣ P`
(`Polynomial.X_dvd_iff`, `P.coeff 0 = 0`), each term is divisible by `X ^ (m i + (k - i))`,
and `m i + (k - i) ≥ m + 1` for `1 ≤ i ≤ k`, `k ≥ 2`, `m ≥ 1`; so its coefficient of degree `m`
vanishes (`Polynomial.coeff_X_pow_mul'`, or `X_pow_dvd_iff`). (ii) `P.comp (C l * X)` has
`coeff j = l ^ j * P.coeff j` (`Polynomial.comp`, `eval₂` of a monomial sum), so it equals
`P.sum fun j a => C (l ^ j * a) * X ^ j`; its `k`-th power has `coeff m = l ^ m * (P ^ k).coeff m`
by induction on `k` with `coeff_mul` and `pow_add` on the antidiagonal. -/
/-- Adding a monomial of degree `m ≥ 1` to a polynomial without constant term does not change
the degree-`m` coefficient of its powers of order at least two; rescaling the variable by `l`
multiplies the degree-`m` coefficient of every power by `l ^ m`. -/
theorem poly_coeff_facts {K : Type*} [CommRing K] :
    (∀ (P : K[X]) (c : K) (m k : ℕ), P.coeff 0 = 0 → 1 ≤ m → 2 ≤ k →
      ((P + Polynomial.C c * Polynomial.X ^ m) ^ k).coeff m = (P ^ k).coeff m) ∧
    (∀ (P : K[X]) (l : K) (k m : ℕ),
      ((P.comp (Polynomial.C l * Polynomial.X)) ^ k).coeff m = l ^ m * (P ^ k).coeff m) := by
  constructor
  · intro P c m k hP0 hm hk
    let Q : K[X] := P.sum fun n a => Polynomial.C a * Polynomial.X ^ (n - 1)
    have hP : P = Polynomial.X * Q := by
      rw [← Polynomial.sum_C_mul_X_pow_eq P]
      dsimp [Q, Polynomial.sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by
        intro hn0
        have hne : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
        apply hne
        simpa [hn0] using hP0
      calc
        Polynomial.C (P.coeff n) * Polynomial.X ^ n =
            Polynomial.C (P.coeff n) * Polynomial.X ^ (n - 1 + 1) := by
              exact congrArg (fun e : ℕ => Polynomial.C (P.coeff n) * Polynomial.X ^ e) (by omega)
        _ = Polynomial.X * (Polynomial.C (P.coeff n) * Polynomial.X ^ (n - 1)) := by
          rw [pow_succ]
          ring
    let R : K[X] := Q + Polynomial.C c * Polynomial.X ^ (m - 1)
    have hpow : (Polynomial.X : K[X]) ^ m = Polynomial.X * Polynomial.X ^ (m - 1) := by
      calc
        Polynomial.X ^ m = Polynomial.X ^ (m - 1 + 1) :=
          congrArg (fun e : ℕ => Polynomial.X ^ e) (Nat.sub_add_cancel (by omega)).symm
        _ = Polynomial.X ^ (m - 1) * Polynomial.X := by rw [pow_succ]
        _ = Polynomial.X * Polynomial.X ^ (m - 1) := by ring
    have hfactor : P + Polynomial.C c * Polynomial.X ^ m = Polynomial.X * R := by
      dsimp [R]
      rw [hP, hpow]
      ring
    rw [hfactor, hP, mul_pow, mul_pow,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    split_ifs with hkm
    · have hcoeff : ∀ n ≤ m - k, Q.coeff n = R.coeff n := by
        intro n hn
        dsimp [R]
        have hlt : n < m - 1 := by omega
        rw [coeff_add]
        have hzero : (Polynomial.C c * Polynomial.X ^ (m - 1)).coeff n = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [Nat.ne_of_lt hlt]
        rw [hzero, add_zero]
      exact (coeff_pow_congr Q R k (m - k) hcoeff).symm
    · rfl
  · intro P l k m
    rw [← Polynomial.pow_comp, coeff_comp_C_mul_X]
    exact mul_comm _ _

end Hilbert16.AdditiveA
