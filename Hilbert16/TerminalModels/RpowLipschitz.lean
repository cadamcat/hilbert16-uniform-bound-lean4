import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
/-! # Lipschitz bound for `(1 + s) ^ q` near zero -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

theorem one_add_rpow_le_two_pow (q : ℝ) {u : ℝ} (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 + u) ^ q ≤ 2 ^ |q| := by
  have h1 : (1 / 2 : ℝ) ≤ 1 + u := by linarith [hu.1]
  have h2 : 1 + u ≤ 3 / 2 := by linarith [hu.2]
  have hpos : 0 < 1 + u := by linarith
  rcases le_or_gt 0 q with hq | hq
  · calc (1 + u) ^ q ≤ (3 / 2 : ℝ) ^ q := Real.rpow_le_rpow hpos.le h2 hq
      _ ≤ 2 ^ q := Real.rpow_le_rpow (by norm_num) (by norm_num) hq
      _ = 2 ^ |q| := by rw [abs_of_nonneg hq]
  · calc (1 + u) ^ q ≤ (1 / 2 : ℝ) ^ q := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hq.le
      _ = 2 ^ |q| := by
          rw [abs_of_neg hq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div,
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]

theorem one_add_rpow_ge_half_pow (q : ℝ) {u : ℝ} (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 / 2 : ℝ) ^ |q| ≤ (1 + u) ^ q := by
  have hpos : 0 < 1 + u := by linarith [hu.1]
  have h := one_add_rpow_le_two_pow (-q) hu
  rw [abs_neg, Real.rpow_neg hpos.le] at h
  have hp : 0 < (1 + u) ^ q := Real.rpow_pos_of_pos hpos q
  have h2 : 0 < (2 : ℝ) ^ |q| := by positivity
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [inv_le_comm₀ hp h2] at h
  exact h

/-- On `[-1/2, 1/2]`, `s ↦ (1 + s) ^ q` is Lipschitz with constant
`|q| * 2 ^ |q - 1|`. -/
theorem one_add_rpow_lipschitz (q : ℝ) {s t : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |(1 + s) ^ q - (1 + t) ^ q| ≤ |q| * 2 ^ |q - 1| * |s - t| := by
  have hderiv : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun u : ℝ => (1 + u) ^ q) (q * (1 + u) ^ (q - 1)) u := by
    intro u hu
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have h := ((hasDerivAt_id' u).const_add 1).rpow_const (p := q) (Or.inl hpos.ne')
    convert h using 1
    ring
  have hbound : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖deriv (fun u : ℝ => (1 + u) ^ q) u‖ ≤ |q| * 2 ^ |q - 1| := by
    intro u hu
    rw [(hderiv u hu).deriv, Real.norm_eq_abs, abs_mul]
    have hpos : 0 < 1 + u := by linarith [hu.1]
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact mul_le_mul_of_nonneg_left (one_add_rpow_le_two_pow (q - 1) hu) (abs_nonneg q)
  have h := (convex_Icc (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hderiv u hu).differentiableAt) hbound ht hs
  simpa [Real.norm_eq_abs] using h

end Hilbert16.TerminalModels
