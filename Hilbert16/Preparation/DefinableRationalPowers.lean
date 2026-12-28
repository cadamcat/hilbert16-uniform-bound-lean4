import Mathlib.Algebra.GroupWithZero.Units.Basic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.Statements
/-!
# Rational powers of positive definable functions

A positive rational power is the unique positive solution of an integer
power equation. Positive and negative numerators give polynomial graph
relations, which can then be composed with any positive definable function.
-/

namespace Hilbert16.Preparation

open Set

private theorem eq_rpow_rat_iff {x y : ℝ} (hx : 0 < x) (q : ℚ) :
    y = Real.rpow x (q : ℝ) ↔ 0 < y ∧ y ^ q.den = x ^ q.num := by
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hden]
  have hpower : (Real.rpow x (q : ℝ)) ^ q.den = x ^ q.num := by
    change (x ^ (q : ℝ)) ^ q.den = x ^ q.num
    rw [← Real.rpow_mul_natCast hx.le (q : ℝ) q.den, hq, Real.rpow_intCast]
  constructor
  · rintro rfl
    exact ⟨Real.rpow_pos_of_pos hx _, hpower⟩
  · rintro ⟨hy, hpow⟩
    exact (pow_left_inj₀ hy.le (Real.rpow_pos_of_pos hx _).le q.den_nz).mp
      (hpow.trans hpower.symm)

private theorem rationalPower_graph (q : ℚ) :
    GloballySubanalyticOn {u : Space 1 | 0 < u 0}
      (fun u => Real.rpow (u 0) (q : ℝ)) := by
  let s : Fin 2 := (0 : Fin 1).castSucc
  let t : Fin 2 := Fin.last 1
  have hpositive (i : Fin 2) : GloballySubanalytic {z : Space 2 | 0 < z i} := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_lt (0 : MvPolynomial (Fin 2) ℝ) (MvPolynomial.X i)
  have hbase := (hpositive s).inter (hpositive t)
  cases hnum : q.num with
  | ofNat k =>
      have heq : GloballySubanalytic {z : Space 2 | z t ^ q.den = z s ^ k} := by
        simpa only [map_pow, MvPolynomial.eval_X] using
          GloballySubanalytic.polynomial_eq ((MvPolynomial.X t) ^ q.den)
            ((MvPolynomial.X s) ^ k)
      change GloballySubanalytic {z : Space 2 | 0 < (Fin.init z) 0 ∧
        z (Fin.last 1) = Real.rpow ((Fin.init z) 0) (q : ℝ)}
      convert hbase.inter heq using 1
      ext z
      change (0 < z s ∧ z t = Real.rpow (z s) (q : ℝ)) ↔
        (0 < z s ∧ 0 < z t) ∧ z t ^ q.den = z s ^ k
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨hpos, hpow⟩ := (eq_rpow_rat_iff hx q).mp hy
        refine ⟨⟨hx, hpos⟩, ?_⟩
        simpa only [hnum, Int.ofNat_eq_natCast, zpow_natCast] using hpow
      · rintro ⟨⟨hx, hy⟩, hpow⟩
        refine ⟨hx, (eq_rpow_rat_iff hx q).mpr ⟨hy, ?_⟩⟩
        simpa only [hnum, Int.ofNat_eq_natCast, zpow_natCast] using hpow
  | negSucc k =>
      have heq : GloballySubanalytic
          {z : Space 2 | z t ^ q.den * z s ^ (k + 1) = 1} := by
        convert GloballySubanalytic.polynomial_eq
          ((MvPolynomial.X t) ^ q.den * (MvPolynomial.X s) ^ (k + 1)) 1 using 1
        ext z
        change (z t ^ q.den * z s ^ (k + 1) = 1) ↔
          MvPolynomial.eval z
            ((MvPolynomial.X t) ^ q.den * (MvPolynomial.X s) ^ (k + 1)) =
              MvPolynomial.eval z 1
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
          MvPolynomial.eval_X, MvPolynomial.eval_X, map_one]
      change GloballySubanalytic {z : Space 2 | 0 < (Fin.init z) 0 ∧
        z (Fin.last 1) = Real.rpow ((Fin.init z) 0) (q : ℝ)}
      convert hbase.inter heq using 1
      ext z
      change (0 < z s ∧ z t = Real.rpow (z s) (q : ℝ)) ↔
        (0 < z s ∧ 0 < z t) ∧ z t ^ q.den * z s ^ (k + 1) = 1
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨hpos, hpow⟩ := (eq_rpow_rat_iff hx q).mp hy
        refine ⟨⟨hx, hpos⟩, ?_⟩
        apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero (k + 1) hx.ne')).mpr
        simpa only [hnum, zpow_negSucc] using hpow
      · rintro ⟨⟨hx, hy⟩, hpow⟩
        refine ⟨hx, (eq_rpow_rat_iff hx q).mpr ⟨hy, ?_⟩⟩
        have hinv := (mul_eq_one_iff_eq_inv₀ (pow_ne_zero (k + 1) hx.ne')).mp hpow
        simpa only [hnum, zpow_negSucc] using hinv

/-- Rational powers preserve definability on a domain where the base is positive. -/
theorem GloballySubanalyticOn.rpow_rat_of_pos {n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hB : GloballySubanalytic B)
    (hpos : ∀ x ∈ B, 0 < f x) (q : ℚ) :
    GloballySubanalyticOn B (fun x => Real.rpow (f x) (q : ℝ)) := by
  let F : Space n → Space 1 := fun x _ => f x
  have hF (j : Fin 1) : GloballySubanalyticOn B (fun x => F x j) := hf
  have hFD : MapsTo F B {u : Space 1 | 0 < u 0} := by
    intro x hx
    exact hpos x hx
  exact (rationalPower_graph q).comp hB F hF hFD

end Hilbert16.Preparation
