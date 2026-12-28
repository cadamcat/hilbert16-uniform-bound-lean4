import Hilbert16.CleanRoom.Calculus.ScheduledVerticalBarrier
/-! # The choices of vertical ends

A uniform backstep makes the target logarithm at least three times
the left logarithm. The right end can then be moved arbitrarily far
along the individual path. Only the left end needs the safe column.
Source: `03-separation.tex:435–499,1335–1374`,
`04-calculus.tex:46–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set

theorem verticalEnd_price {A x y : ℝ} (pos : 0 < A) (bound : Real.log (2 * A) + x ≤ y) :
    A * Real.exp x ≤ Real.exp y / 2 := by
  have h := Real.exp_le_exp.mpr bound
  rw [Real.exp_add, Real.exp_log (by positivity : 0 < 2 * A)] at h
  linarith

theorem verticalEnds {U : Set ℂ} {h L : ℂ → ℂ}
    (bounded : Bornology.IsBounded U) (hol : DiffContOnCl ℂ h U) (coord : DiffContOnCl ℂ L U)
    {M A x y t : ℝ} (pos : 0 < M) (growth : 0 < A)
    (angle : ∀ w ∈ closure U, |(L w).im| ≤ 5 * Real.pi / 18)
    (front : ∀ w ∈ frontier U, ‖h w‖ ≤ M ∨
      ((L w).re ≤ x + 2 ∧ ‖h w‖ ≤ M * Real.exp (A * Real.exp x)) ∨
      (y - 2 ≤ (L w).re ∧ ‖h w‖ ≤ M * Real.exp (A * Real.exp y)))
    {z : ℂ} (inside : z ∈ U) (height : |(L z).re - t| ≤ 2)
    (early : 3 * x ≤ t) (large : 3 * (Real.log (2 * A) + 4) ≤ t)
    (later : 6 * t + 5 * Real.log (2 * A) + 30 ≤ y) :
    ‖h z‖ ≤ M * Real.exp 2 := by
  apply verticalMaximum (a := Real.log (2 * A) + 2 * x + 2)
    (b := Real.log (2 * A) - y / 5 + 3) bounded hol coord pos angle _ inside
  · linarith [(abs_le.mp height).1]
  · linarith [(abs_le.mp height).2]
  · intro w hw
    rcases front w hw with lateral | ⟨le, earlier⟩ | ⟨ge, right⟩
    · exact Or.inl lateral
    · exact Or.inr (Or.inl (earlier.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (verticalEnd_price growth (by linarith))) pos.le)))
    · exact Or.inr (Or.inr (right.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (verticalEnd_price growth (by linarith))) pos.le)))

#print axioms verticalEnds

end Hilbert16.CleanRoom.Route
