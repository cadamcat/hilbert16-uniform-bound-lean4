import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
/-!
# Integer weights of rational rates

A positive common multiple of the denominator of a nonzero rational turns its
absolute value into a positive natural weight.
-/

namespace Hilbert16.BoxKernels

/-
Proof sketch. Write `n = q.den * m` (from `hd`), so `n / q.den = m` (`Nat.mul_div_cancel_left`,
`q.den_pos`) and `m > 0` since `n > 0`. Then `(q.num.natAbs * m : ℝ) = |q.num| * m` and
`|(q : ℝ)| = |q.num| / q.den` (`Rat.cast_def`, `abs_div`, `Nat.abs_cast`), so
`n * |q| = q.den * m * |q.num| / q.den = |q.num| * m`. Positivity: `q.num ≠ 0` from `q ≠ 0`
(`Rat.num_ne_zero`), so `natAbs ≠ 0`, times `m > 0`.
-/
theorem rat_weight (q : ℚ) (hq : q ≠ 0) (n : ℕ) (hn : 0 < n) (hd : q.den ∣ n) :
    0 < q.num.natAbs * (n / q.den) ∧
      (((q.num.natAbs * (n / q.den) : ℕ) : ℝ)) = (n : ℝ) * |(q : ℝ)| := by
  rcases hd with ⟨m, hm⟩
  have hden : 0 < q.den := q.den_pos
  have hquot : n / q.den = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m hden
  have hmpos : 0 < m := by
    by_contra hm0
    have hmz : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hmz] at hm
    simp at hm
    omega
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnumabs : 0 < q.num.natAbs := by
    apply Nat.pos_of_ne_zero
    intro habs
    apply hnum
    exact Int.natAbs_eq_zero.mp habs
  have hdenR : (0 : ℝ) < (q.den : ℝ) := by
    exact_mod_cast hden
  have hqabs : |(q : ℝ)| = |(q.num : ℝ)| / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div]
    simp only [abs_of_pos hdenR]
  have hnumabsR : (q.num.natAbs : ℝ) = |(q.num : ℝ)| :=
    by simpa only [Int.cast_abs] using (Nat.cast_natAbs (α := ℝ) q.num)
  constructor
  · rw [hquot]
    exact Nat.mul_pos hnumabs hmpos
  · rw [hquot, Nat.cast_mul, hnumabsR, hm, Nat.cast_mul, hqabs]
    calc
      |(q.num : ℝ)| * (m : ℝ) = (m : ℝ) * |(q.num : ℝ)| := mul_comm _ _
      _ = ((q.den : ℝ) * ((m : ℝ) * |(q.num : ℝ)|)) / (q.den : ℝ) :=
        (mul_div_cancel_left₀ ((m : ℝ) * |(q.num : ℝ)|) (ne_of_gt hdenR)).symm
      _ = ((q.den : ℝ) * (m : ℝ)) * (|(q.num : ℝ)| / (q.den : ℝ)) := by
        rw [← mul_div_assoc]
        rw [← mul_assoc]

end Hilbert16.BoxKernels
