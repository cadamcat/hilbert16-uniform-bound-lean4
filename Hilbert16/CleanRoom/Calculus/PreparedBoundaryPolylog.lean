import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
/-! # The real polylogarithmic speed of the free boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- At each level the exponentiation contributes the old tower's speed
as the new logarithmic speed. Each level costs one extra factor of
(1+log T) in the polylogarithmic bound.
Source: `02-flags.tex:380–385,449–468`. -/
theorem freeBoundaryTower_polylog_speed {u v C : ℝ} (uOne : 1 ≤ u) (Cnonnegative : 0 ≤ C)
    (power depth : ℕ) (terminal : v ≤ C * u * (1 + Real.log u) ^ power) :
    let Y := (Real.exp^[depth]) (Real.exp u ^ 2)
    let W := freeBoundaryTowerDerivative (Real.exp u) v depth
    2 ≤ Y ∧ W ≤ (2 * C) * Y * (1 + Real.log Y) ^ (power + 1 + depth) := by
  let Y (j : ℕ) := (Real.exp^[j]) (Real.exp u ^ 2)
  let W := freeBoundaryTowerDerivative (Real.exp u) v
  change 2 ≤ Y depth ∧ W depth ≤ (2 * C) * Y depth * (1 + Real.log (Y depth)) ^ (power + 1 + depth)
  induction depth with
  | zero =>
    have uPos := zero_lt_one.trans_le uOne
    have eTwo : 2 ≤ Real.exp u := by linarith only [Real.add_one_le_exp u, uOne]
    have yTwo : 2 ≤ Y 0 := by
      change 2 ≤ Real.exp u ^ 2
      have ePos := Real.exp_pos u
      nlinarith only [eTwo, mul_nonneg ePos.le (show 0 ≤ Real.exp u - 1 by linarith only [eTwo])]
    have logY : Real.log (Y 0) = 2 * u := by
      change Real.log (Real.exp u ^ 2) = 2 * u
      rw [Real.log_pow, Real.log_exp] <;> norm_num
    have logNonnegative : 0 ≤ 1 + Real.log u := by linarith only [Real.log_nonneg uOne]
    have logBound : 1 + Real.log u ≤ u := by linarith only [Real.log_le_sub_one_of_pos uPos]
    have upper : v ≤ C * (1 + Real.log (Y 0)) ^ (power + 1) := calc
      _ ≤ C * u * (1 + Real.log u) ^ power := terminal
      _ ≤ C * u * u ^ power := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ logNonnegative logBound _) (mul_nonneg Cnonnegative uPos.le)
      _ = C * u ^ (power + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ uPos.le (by rw [logY]; linarith only [uOne]) _) Cnonnegative
    have pay := mul_le_mul_of_nonneg_left upper (show 0 ≤ 2 * Y 0 by linarith only [yTwo])
    refine ⟨yTwo, ?_⟩
    change 2 * Y 0 * v ≤ (2 * C) * Y 0 * (1 + Real.log (Y 0)) ^ (power + 1)
    linarith only [pay]
  | succ depth ih =>
    have yStep : Y (depth + 1) = Real.exp (Y depth) := Function.iterate_succ_apply' _ _ _
    have wStep : W (depth + 1) = Real.exp (Y depth) * W depth := rfl
    have one : 1 ≤ Y depth := (by norm_num : (1 : ℝ) ≤ 2).trans ih.1
    have positive := zero_lt_one.trans_le one
    have bound : 1 + Real.log (Y depth) ≤ 1 + Y depth := by
      linarith only [Real.log_le_sub_one_of_pos positive]
    have logNonnegative : 0 ≤ 1 + Real.log (Y depth) := by linarith only [Real.log_nonneg one]
    have newBound : W depth ≤ (2 * C) * (1 + Y depth) ^ (power + 1 + (depth + 1)) := calc
      _ ≤ (2 * C) * Y depth * (1 + Real.log (Y depth)) ^ (power + 1 + depth) := ih.2
      _ ≤ (2 * C) * (1 + Y depth) * (1 + Y depth) ^ (power + 1 + depth) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · exact pow_le_pow_left₀ logNonnegative bound _
        · positivity
        · positivity
      _ = _ := by
        rw [show power + 1 + (depth + 1) = (power + 1 + depth) + 1 by omega, pow_succ]
        ring
    rw [yStep, wStep, Real.log_exp]
    refine ⟨by linarith only [Real.add_one_le_exp (Y depth), ih.1], ?_⟩
    have paid := mul_le_mul_of_nonneg_left newBound (Real.exp_pos (Y depth)).le
    linarith only [paid]

/-- At a free boundary its adjacent speed gap is bounded by the
gap itself times a power of its logarithm. Source:
`02-flags.tex:449–468`. -/
theorem freeBoundary_gap_polylog_speed {Y W x f s C : ℝ} (power : ℕ)
    (yLarge : 2 ≤ Y) (offset : 0 ≤ x) (nextValue : f ≤ Y / 2)
    (nextSpeed : 0 ≤ s) (Cnonnegative : 0 ≤ C)
    (tower : W ≤ C * Y * (1 + Real.log Y) ^ power) :
    let gap := Y ^ 2 + x - f
    2 * Y * W + x - s ≤ (4 * C + 1) * gap * (1 + Real.log gap) ^ power := by
  intro gap
  have yPos : 0 < Y := by linarith only [yLarge]
  have square : Y ≤ Y ^ 2 / 2 := by
    nlinarith only [mul_nonneg yPos.le (sub_nonneg.mpr yLarge)]
  have lower : Y ^ 2 / 2 + x ≤ gap := by dsimp only [gap]; linarith only [square, nextValue, yPos]
  have yLeGap : Y ≤ gap := by linarith only [square, lower, offset]
  have gapOne : 1 ≤ gap := by linarith only [yLarge, yLeGap]
  have logOne : 1 ≤ 1 + Real.log gap := by linarith only [Real.log_nonneg gapOne]
  have yLogNonnegative : 0 ≤ 1 + Real.log Y := by linarith only [Real.log_nonneg (by linarith : 1 ≤ Y)]
  have poly : (1 + Real.log Y) ^ power ≤ (1 + Real.log gap) ^ power :=
    pow_le_pow_left₀ yLogNonnegative (add_le_add le_rfl (Real.log_le_log yPos yLeGap)) _
  have speedY := mul_le_mul_of_nonneg_left tower (show 0 ≤ 2 * Y by positivity)
  have pay := mul_le_mul_of_nonneg_left poly (show 0 ≤ 2 * C * Y ^ 2 by positivity)
  have squarePay := mul_le_mul_of_nonneg_right (show Y ^ 2 ≤ 2 * gap by linarith only [lower, offset])
    (show 0 ≤ 2 * C * (1 + Real.log gap) ^ power by positivity)
  have offsetPay : x ≤ gap * (1 + Real.log gap) ^ power := calc
    _ ≤ gap := by linarith only [lower, sq_nonneg Y]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ logOne) (zero_le_one.trans gapOne)
  linarith only [speedY, pay, squarePay, offsetPay, nextSpeed]

#print axioms freeBoundaryTower_polylog_speed
#print axioms freeBoundary_gap_polylog_speed

end Hilbert16.CleanRoom
