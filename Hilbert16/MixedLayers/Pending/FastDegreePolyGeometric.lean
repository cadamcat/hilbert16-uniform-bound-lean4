import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.OneRateLayers.Pending.LayerMajorantWeights
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      nlinarith

private theorem one_add_pow_le (p : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ p ≤ 1 + ((2 : ℝ) ^ p - 1) * t := by
  induction p with
  | zero => simp
  | succ p ih =>
      have hpow := one_le_two_pow p
      have hA : 0 ≤ (2 : ℝ) ^ p - 1 := by linarith
      have ht2 : t ^ 2 ≤ t := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hmul : ((2 : ℝ) ^ p - 1) * t ^ 2 ≤ ((2 : ℝ) ^ p - 1) * t :=
        mul_le_mul_of_nonneg_left ht2 hA
      calc
        (1 + t) ^ (p + 1) = (1 + t) ^ p * (1 + t) := by rw [pow_succ]
        _ ≤ (1 + ((2 : ℝ) ^ p - 1) * t) * (1 + t) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        _ = 1 + (2 : ℝ) ^ p * t + ((2 : ℝ) ^ p - 1) * t ^ 2 := by ring
        _ ≤ 1 + (2 : ℝ) ^ p * t + ((2 : ℝ) ^ p - 1) * t := by nlinarith [hmul]
        _ = 1 + ((2 : ℝ) ^ (p + 1) - 1) * t := by rw [pow_succ]; ring

/-- Geometric weights in the total fast degree remain summable after a polynomial factor in the degree.
Source: `08-mixed.tex:1094–1118`. -/
theorem summable_fastDegree_poly_geometric (k p : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun ν : Fin k → ℕ =>
      ((additiveFastDegree ν : ℝ) + 1) ^ p * x ^ additiveFastDegree ν) := by
  by_cases hx : x = 0
  · subst x
    have heq : (fun ν : Fin k → ℕ =>
        ((additiveFastDegree ν : ℝ) + 1) ^ p * (0 : ℝ) ^ additiveFastDegree ν) =
        (fun ν : Fin k → ℕ => (0 : ℝ) ^ additiveFastDegree ν) := by
      funext ν
      by_cases hd : additiveFastDegree ν = 0
      · simp [hd]
      · simp [hd]
    rw [heq]
    exact Hilbert16.OneRateLayers.summable_fastDegree_geometric k (by norm_num) (by norm_num)
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    let y : ℝ := (1 + x) / 2
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hxy : x < y := by dsimp [y]; linarith
    have hy1 : y < 1 := by dsimp [y]; linarith
    let q : ℝ := x / y
    have hq0 : 0 < q := div_pos hxpos hy0
    have hq1 : q < 1 := (div_lt_one₀ hy0).2 hxy
    let A : ℝ := (2 : ℝ) ^ p - 1
    have hA0 : 0 ≤ A := by
      dsimp [A]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ p := by
        induction p with
        | zero => simp
        | succ p ih =>
            rw [pow_succ]
            nlinarith
      linarith
    have hpoly (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
        (1 + t) ^ p ≤ 1 + A * t := by
      simpa [A] using (one_add_pow_le p ht0 ht1)
    let B : ℝ := q * A / (1 - q)
    obtain ⟨N, hN⟩ := exists_nat_gt B
    let a : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ p * q ^ n
    have hstep (n : ℕ) (hn : N ≤ n) : a (n + 1) ≤ a n := by
      have hn' : (N : ℝ) ≤ (n : ℝ) + 1 := by
        have hnNat : N ≤ n + 1 := by omega
        exact_mod_cast hnNat
      have hBn : B < (n : ℝ) + 1 := lt_of_lt_of_le hN hn'
      have hden : 0 < 1 - q := sub_pos.mpr hq1
      have hcross : q * A < ((n : ℝ) + 1) * (1 - q) := by
        calc
          q * A = (q * A / (1 - q)) * (1 - q) := by
            field_simp [ne_of_gt hden]
          _ < ((n : ℝ) + 1) * (1 - q) := by
            exact mul_lt_mul_of_pos_right (by simpa [B] using hBn) hden
      have hm : 0 < (n : ℝ) + 1 := by positivity
      have hsmall : q * (1 + A / ((n : ℝ) + 1)) < 1 := by
        have hquot : q * A / ((n : ℝ) + 1) < 1 - q :=
          (div_lt_iff₀ hm).2 (by simpa [mul_comm] using hcross)
        calc
          q * (1 + A / ((n : ℝ) + 1)) = q + q * A / ((n : ℝ) + 1) := by ring
          _ < q + (1 - q) := by nlinarith [hquot]
          _ = 1 := by ring
      have ht0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one₀ hm]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hprod : (1 + 1 / ((n : ℝ) + 1)) ^ p * q ≤ 1 := by
        calc
          (1 + 1 / ((n : ℝ) + 1)) ^ p * q ≤
              (1 + A / ((n : ℝ) + 1)) * q :=
            mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using hpoly _ ht0 ht1) hq0.le
          _ ≤ 1 := le_of_lt (by simpa [mul_comm] using hsmall)
      have hmpos : 0 < (n : ℝ) + 1 := hm
      have hfactor : (n : ℝ) + 2 = ((n : ℝ) + 1) * (1 + 1 / ((n : ℝ) + 1)) := by
        field_simp [ne_of_gt hmpos]
        ring
      have hcoeff : ((n : ℝ) + 2) ^ p * q ≤ ((n : ℝ) + 1) ^ p := by
        rw [hfactor, mul_pow]
        calc
          ((n : ℝ) + 1) ^ p * (1 + 1 / ((n : ℝ) + 1)) ^ p * q =
              ((n : ℝ) + 1) ^ p * ((1 + 1 / ((n : ℝ) + 1)) ^ p * q) := by ring
          _ ≤ ((n : ℝ) + 1) ^ p * 1 :=
            mul_le_mul_of_nonneg_left hprod (pow_nonneg (by positivity) _)
          _ = ((n : ℝ) + 1) ^ p := by ring
      dsimp [a]
      calc
        ((↑(n + 1 : ℕ) : ℝ) + 1) ^ p * q ^ (n + 1) =
            (((n : ℝ) + 2) ^ p * q) * q ^ n := by
              rw [pow_succ]
              push_cast
              ring
        _ ≤ ((n : ℝ) + 1) ^ p * q ^ n :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hq0.le _)
    have htail (n : ℕ) (hn : N ≤ n) : a n ≤ a N := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact (hstep n hn).trans ih
    have hprefix (n : ℕ) (hn : n ≤ N) : a n ≤ ((N : ℝ) + 1) ^ p := by
      dsimp [a]
      have hbase : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have hnNat : n + 1 ≤ N + 1 := Nat.add_le_add_right hn 1
        exact_mod_cast hnNat
      have hpow : ((n : ℝ) + 1) ^ p ≤ ((N : ℝ) + 1) ^ p :=
        pow_le_pow_left₀ (by positivity) hbase p
      have hqpow : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
      calc
        ((n : ℝ) + 1) ^ p * q ^ n ≤ ((N : ℝ) + 1) ^ p * q ^ n :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hq0.le _)
        _ ≤ ((N : ℝ) + 1) ^ p * 1 :=
          mul_le_mul_of_nonneg_left hqpow (pow_nonneg (by positivity) _)
        _ = ((N : ℝ) + 1) ^ p := by ring
    have hbound (n : ℕ) : a n ≤ ((N : ℝ) + 1) ^ p := by
      by_cases hn : n < N
      · exact hprefix n (Nat.le_of_lt hn)
      · exact (htail n (Nat.le_of_not_gt hn)).trans (hprefix N le_rfl)
    have hqy : q * y = x := by
      dsimp [q]
      exact div_mul_cancel₀ x (ne_of_gt hy0)
    have hpow (d : ℕ) : q ^ d * y ^ d = x ^ d := by
      rw [← mul_pow, hqy]
    have hle (ν : Fin k → ℕ) :
        ((additiveFastDegree ν : ℝ) + 1) ^ p * x ^ additiveFastDegree ν ≤
          ((N : ℝ) + 1) ^ p * y ^ additiveFastDegree ν := by
      calc
        _ = ((additiveFastDegree ν : ℝ) + 1) ^ p *
            (q ^ additiveFastDegree ν * y ^ additiveFastDegree ν) := by
              rw [hpow]
        _ = (((additiveFastDegree ν : ℝ) + 1) ^ p * q ^ additiveFastDegree ν) *
            y ^ additiveFastDegree ν := by ring
        _ ≤ ((N : ℝ) + 1) ^ p * y ^ additiveFastDegree ν :=
          mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg (le_of_lt hy0) _)
    have hsum : Summable (fun ν : Fin k → ℕ => ((N : ℝ) + 1) ^ p *
        y ^ additiveFastDegree ν) :=
      (Hilbert16.OneRateLayers.summable_fastDegree_geometric k (le_of_lt hy0) hy1).mul_left
        (((N : ℝ) + 1) ^ p)
    exact hsum.of_nonneg_of_le (fun ν => by positivity) hle

end Hilbert16.MixedLayers
