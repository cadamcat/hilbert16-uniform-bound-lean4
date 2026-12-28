import Hilbert16.Blueprint.FlagGeometry
/-! # Exponential sums with a leading term

A sum `∑ a_j e^{x_j}` whose coefficients vanish before an index `p` lies within `(∑ |a_j|) e^{x_p - G}` of its leading
term `a_p e^{x_p}` when every later `x_j` lies at least `G` below `x_p`. An exponential beats any affine function: past
an explicit level, `a e^X - X - M` exceeds any given bound for `a > 0`.
Source: `02-flags.tex:33–49,389–404`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Finset

variable {m : ℕ}

/-- An exponential sum lies near its leading term. -/
theorem expSum_near_leading (a x : Fin m → ℝ) (p : Fin m) (zero : ∀ j, j < p → a j = 0) {G : ℝ}
    (gaps : ∀ j, p < j → G ≤ x p - x j) :
    |∑ j, a j * Real.exp (x j) - a p * Real.exp (x p)| ≤ (∑ j, |a j|) * Real.exp (x p - G) := by
  have split : ∑ j, a j * Real.exp (x j) - a p * Real.exp (x p) =
      ∑ j, (a j * Real.exp (x j) - if j = p then a p * Real.exp (x p) else 0) := by
    rw [sum_sub_distrib, sum_ite_eq' univ p, if_pos (mem_univ p)]
  rw [split, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have epos : 0 ≤ |a j| * Real.exp (x p - G) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  rcases lt_trichotomy j p with h | h | h
  · rw [if_neg h.ne, zero j h]
    simp
  · subst h
    rw [if_pos rfl, sub_self, abs_zero]
    exact epos
  · rw [if_neg h.ne', sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [gaps j h])) (abs_nonneg _)

/-- The level past which `a e^X - X - M` exceeds `L`. -/
def expLevel (a M L : ℝ) : ℝ := 2 * (|M| + |L| + 2) / a + 2

/-- Past its level, `a e^X - X - M` exceeds `L`. -/
theorem exp_beats {a M L X : ℝ} (apos : 0 < a) (large : expLevel a M L ≤ X) : L ≤ a * Real.exp X - X - M := by
  unfold expLevel at large
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = |M| + |L| + 1 := ⟨_, rfl⟩
  have Qpos : 1 ≤ Q := by rw [hQ]; linarith [abs_nonneg M, abs_nonneg L]
  have large' : 2 * (Q + 1) / a + 2 ≤ X := by
    have same : (2 : ℝ) * (Q + 1) = 2 * (|M| + |L| + 2) := by rw [hQ]; ring
    rw [same]
    exact large
  have q : 0 < 2 * (Q + 1) / a := div_pos (by linarith) apos
  have X1 : 2 ≤ X := by linarith
  have quad := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ X by linarith)
  have hmul := mul_le_mul_of_nonneg_left large' apos.le
  have cancel : a * (2 * (Q + 1) / a) = 2 * (Q + 1) := by field_simp
  rw [mul_add, cancel] at hmul
  have scaled : Q ≤ a * X / 2 - 1 := by linarith
  have product : X * Q ≤ X * (a * X / 2 - 1) := mul_le_mul_of_nonneg_left scaled (by linarith)
  have grow : X * (a * X / 2 - 1) ≤ a * Real.exp X - X := by nlinarith
  have one : Q ≤ X * Q := by nlinarith
  linarith [le_abs_self L, le_abs_self M]

#print axioms expSum_near_leading
#print axioms exp_beats

end Hilbert16.CleanRoom.LeftSlack
