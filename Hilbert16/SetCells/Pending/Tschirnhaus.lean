import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
/-!
# The Tschirnhaus transform of a monic polynomial
-/

namespace Hilbert16.SetCells.Reduced

/-- The shift of the Tschirnhaus transform. -/
noncomputable def tschShift {d : ℕ} (a : Fin (d + 1) → ℝ) : ℝ := a (Fin.last d) / (d + 1)

/-- The coefficients after the Tschirnhaus transform. -/
noncomputable def tschCoeff {d : ℕ} (a : Fin (d + 1) → ℝ) (j : ℕ) : ℝ :=
  ((d + 1).choose j : ℝ) * (-tschShift a) ^ (d + 1 - j) +
    ∑ i : Fin (d + 1), a i * ((i : ℕ).choose j : ℝ) * (-tschShift a) ^ ((i : ℕ) - j)

open Finset

private lemma tschCoeff_succ_self {d : ℕ} (a : Fin (d + 1) → ℝ) :
    tschCoeff a (d + 1) = 1 := by
  dsimp [tschCoeff]
  rw [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
  have hsum : ∑ i : Fin (d + 1), a i * ((i : ℕ).choose (d + 1) : ℝ) * (-tschShift a) ^ ((i : ℕ) - (d + 1)) = 0 := by
    apply sum_eq_zero
    intro i _
    have hlt : (i : ℕ) < d + 1 := i.isLt
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  rw [hsum, add_zero]

private lemma tschCoeff_self {d : ℕ} (a : Fin (d + 1) → ℝ) :
    tschCoeff a d = 0 := by
  dsimp [tschCoeff]
  have hchoose : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
  rw [hchoose, Nat.cast_add, Nat.cast_one]
  have hsub : d + 1 - d = 1 := by omega
  rw [hsub, pow_one]
  have hsum : ∑ i : Fin (d + 1), a i * ((i : ℕ).choose d : ℝ) * (-tschShift a) ^ ((i : ℕ) - d) =
      a (Fin.last d) := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin d, a (i.castSucc) * (((i.castSucc : ℕ).choose d : ℝ)) * (-tschShift a) ^ ((i.castSucc : ℕ) - d) = 0 := by
      apply sum_eq_zero
      intro i _
      have hlt : (i.castSucc : ℕ) < d := i.isLt
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
    rw [hcast, zero_add]
    have hlast : (Fin.last d : ℕ) = d := Fin.val_last d
    rw [hlast, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, mul_one]
  rw [hsum]
  dsimp [tschShift]
  have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_neg, mul_div_cancel₀ (a (Fin.last d)) hne, neg_add_cancel]

private lemma add_pow_term (x y : ℝ) (n m : ℕ) :
    x ^ m * y ^ (n - m) * ↑(n.choose m) = ((n.choose m : ℝ) * y ^ (n - m)) * x ^ m := by
  ring

private lemma sum_range_choose_extend (d : ℕ) (n : ℕ) (hn : n ≤ d + 1) (x y : ℝ) :
    ∑ j ∈ range (d + 2), ((n.choose j : ℝ) * y ^ (n - j)) * x ^ j =
      (x + y) ^ n := by
  have hpow := add_pow x y n
  have h1 : ∑ j ∈ range (n + 1), ((n.choose j : ℝ) * y ^ (n - j)) * x ^ j = (x + y) ^ n := by
    rw [hpow]
    apply sum_congr rfl
    intro m _
    exact (add_pow_term x y n m).symm
  rw [← h1]
  symm
  apply sum_subset (range_mono (by omega))
  intro j hj hnot
  rw [mem_range] at hnot
  have hlt : n < j := by omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]

private lemma sum_range_tschCoeff {d : ℕ} (a : Fin (d + 1) → ℝ) (z : ℝ) :
    ∑ j ∈ range (d + 2), tschCoeff a j * z ^ j =
      z ^ (d + 1) + ∑ j : Fin d, tschCoeff a j * z ^ (j : ℕ) := by
  rw [sum_range_succ, sum_range_succ, add_assoc]
  rw [tschCoeff_self, zero_mul, zero_add]
  rw [tschCoeff_succ_self, one_mul]
  rw [sum_range]
  rw [add_comm]

/-- Tschirnhaus transform: substituting `T = z − σ` with `σ = a_d / (d + 1)` in a monic
polynomial of degree `d + 1` kills the coefficient of `z ^ d`.
Source: refs/lion-rolin-1997-aif-1583.txt:676–682 (`Q(b, z) = P(a, z − a₁/d)`).

Sketch. Write `T ^ (d + 1) + ∑ a_i T ^ i = ∑_{i ≤ d + 1} ã_i (z − σ) ^ i` with
`ã_{d+1} = 1`, expand each power by `add_pow` (terms with `j > i` vanish since
`i.choose j = 0`, so all inner sums may run over `range (d + 2)`), swap the sums
(`Finset.sum_comm`), and identify the coefficient of `z ^ j` with `tschCoeff a j`.
The coefficient of `z ^ (d + 1)` is `1`, the one of `z ^ d` is
`(d + 1)(−σ) + a_d = 0`. -/
theorem tschirnhaus_identity {d : ℕ} (a : Fin (d + 1) → ℝ) (T : ℝ) :
    T ^ (d + 1) + ∑ i : Fin (d + 1), a i * T ^ (i : ℕ) =
      (T + tschShift a) ^ (d + 1) +
        ∑ j : Fin d, tschCoeff a j * (T + tschShift a) ^ (j : ℕ) := by
  let z := T + tschShift a
  have hz : T = z + -tschShift a := by
    dsimp [z]
    ring
  have h_lhs : T ^ (d + 1) + ∑ i : Fin (d + 1), a i * T ^ (i : ℕ) =
      ∑ j ∈ range (d + 2), tschCoeff a j * z ^ j := by
    nth_rw 1 [hz]
    have hT_pow : (z + -tschShift a) ^ (d + 1) =
        ∑ j ∈ range (d + 2), ((d + 1).choose j : ℝ) * (-tschShift a) ^ (d + 1 - j) * z ^ j := by
      rw [← sum_range_choose_extend d (d + 1) le_rfl z (-tschShift a)]
    rw [hT_pow]
    have hi_pow (i : Fin (d + 1)) :
        a i * T ^ (i : ℕ) =
          ∑ j ∈ range (d + 2), a i * (((i : ℕ).choose j : ℝ) * (-tschShift a) ^ ((i : ℕ) - j)) * z ^ j := by
      nth_rw 1 [hz]
      rw [← sum_range_choose_extend d (i : ℕ) (le_of_lt i.isLt) z (-tschShift a)]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    have hsum_i : ∑ i : Fin (d + 1), a i * T ^ (i : ℕ) =
        ∑ j ∈ range (d + 2), (∑ i : Fin (d + 1), a i * ((i : ℕ).choose j : ℝ) * (-tschShift a) ^ ((i : ℕ) - j)) * z ^ j := by
      have hstep1 : ∑ i : Fin (d + 1), a i * T ^ (i : ℕ) =
          ∑ i : Fin (d + 1), ∑ j ∈ range (d + 2), a i * (((i : ℕ).choose j : ℝ) * (-tschShift a) ^ ((i : ℕ) - j)) * z ^ j := by
        apply sum_congr rfl
        intro i _
        exact hi_pow i
      rw [hstep1, sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul]
      apply congrArg (· * z ^ j)
      apply sum_congr rfl
      intro i _
      ring
    rw [hsum_i]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [tschCoeff]
    ring
  rw [h_lhs]
  exact sum_range_tschCoeff a z


end Hilbert16.SetCells.Reduced
