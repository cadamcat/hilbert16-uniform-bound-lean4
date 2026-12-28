import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
/-! # Real domination across a free-to-dependent boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- The derivative of the positive tower whose first value is the square
of the terminal free scale. Source: `02-flags.tex:289–336,449–467`. -/
def freeBoundaryTowerDerivative (z speed : ℝ) : ℕ → ℝ
  | 0 => 2 * z ^ 2 * speed
  | n + 1 => Real.exp ((Real.exp^[n]) (z ^ 2)) * freeBoundaryTowerDerivative z speed n

/-- Differentiate the tower along the unchanged terminal free logarithm.
Source: `02-flags.tex:327–336,449–467`. -/
theorem freeBoundaryTower_hasDerivAt {f : ℝ → ℝ} {speed t : ℝ}
    (hf : HasDerivAt f speed t) (n : ℕ) :
    HasDerivAt (fun u => (Real.exp^[n]) (Real.exp (f u) ^ 2))
      (freeBoundaryTowerDerivative (Real.exp (f t)) speed n) t := by
  induction n with
  | zero =>
    change HasDerivAt (fun u => Real.exp (f u) ^ 2) (2 * Real.exp (f t) ^ 2 * speed) t
    convert hf.exp.pow 2 using 1 <;> ring
  | succ n ih =>
    rw [show (fun u => (Real.exp^[n + 1]) (Real.exp (f u) ^ 2)) =
      (fun u => Real.exp ((Real.exp^[n]) (Real.exp (f u) ^ 2))) from
        funext fun _ => Function.iterate_succ_apply' _ _ _]
    simpa only [freeBoundaryTowerDerivative] using ih.exp

/-- Each upper bound through a dependent leading child is dominated by
one level of the boundary tower, with a factor of two to spare in the
logarithm. The derivative comparison uses the same column and does not
require a bound on the derivative of the interpolation parameters.
Source: `02-flags.tex:409–424,449–467`. -/
theorem freeBoundaryTower_dominates_chain {C z v : ℝ} (hC : 0 ≤ C)
    (zLarge : 4 * C ≤ z) (zOne : 1 ≤ z) (vOne : 1 ≤ v)
    (d : ℕ) (f s : ℕ → ℝ) (first : f 0 ≤ C * z) (firstRate : s 0 ≤ C * z * v)
    (rateNonneg : ∀ j ≤ d, 0 ≤ s j)
    (step : ∀ j < d, f (j + 1) ≤ C * Real.exp (f j) ∧
      s (j + 1) ≤ C * Real.exp (f j) * s j) :
    f d ≤ (Real.exp^[d]) (z ^ 2) / 2 ∧
      s d ≤ freeBoundaryTowerDerivative z v d ∧
      z ^ 2 ≤ (Real.exp^[d]) (z ^ 2) ∧
      2 * z ^ 2 * v ≤ freeBoundaryTowerDerivative z v d := by
  let Y := fun n => (Real.exp^[n]) (z ^ 2)
  let W := freeBoundaryTowerDerivative z v
  have hz : 0 ≤ z := zero_le_one.trans zOne
  have hv : 0 ≤ v := zero_le_one.trans vOne
  have zSquare : z ≤ z ^ 2 := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr zOne)]
  have start : C * z ≤ z ^ 2 / 2 := by
    have twice : 2 * C ≤ z := by linarith only [hC, zLarge]
    nlinarith only [mul_le_mul_of_nonneg_right twice hz]
  have extend (n : ℕ) (hn : n ≤ d) :
      f n ≤ Y n / 2 ∧ s n ≤ W n ∧ z ^ 2 ≤ Y n ∧ 2 * z ^ 2 * v ≤ W n := by
    induction n with
    | zero =>
      change f 0 ≤ z ^ 2 / 2 ∧ s 0 ≤ 2 * z ^ 2 * v ∧ z ^ 2 ≤ z ^ 2 ∧ 2 * z ^ 2 * v ≤ 2 * z ^ 2 * v
      refine ⟨first.trans start, firstRate.trans ?_, le_rfl, le_rfl⟩
      exact mul_le_mul_of_nonneg_right (start.trans (by nlinarith only [sq_nonneg z])) hv
    | succ n ih =>
      obtain ⟨fBound, sBound, yLower, wLower⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨value, rate⟩ := step n (by omega)
      have yNonneg : 0 ≤ Y n := (sq_nonneg z).trans yLower
      have wNonneg : 0 ≤ W n := (mul_nonneg (by positivity) hv).trans wLower
      have enough : C ≤ Real.exp (Y n / 2) / 2 := by
        have exp := Real.add_one_le_exp (Y n / 2)
        have base := zSquare.trans yLower
        linarith only [zLarge, base, exp]
      have factor : C * Real.exp (f n) ≤ Real.exp (Y n) / 2 := calc
        _ ≤ C * Real.exp (Y n / 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr fBound) hC
        _ ≤ (Real.exp (Y n / 2) / 2) * Real.exp (Y n / 2) :=
          mul_le_mul_of_nonneg_right enough (Real.exp_pos _).le
        _ = _ := by
          rw [show (Real.exp (Y n / 2) / 2) * Real.exp (Y n / 2) =
            (Real.exp (Y n / 2) * Real.exp (Y n / 2)) / 2 by ring, ← Real.exp_add]
          ring_nf
      have yStep : Y (n + 1) = Real.exp (Y n) := Function.iterate_succ_apply' _ _ _
      have wStep : W (n + 1) = Real.exp (Y n) * W n := rfl
      rw [yStep, wStep]
      refine ⟨value.trans factor, rate.trans ?_, yLower.trans ?_, wLower.trans ?_⟩
      · exact mul_le_mul (factor.trans (by linarith only [(Real.exp_pos (Y n)).le])) sBound
          (rateNonneg n (Nat.le_of_succ_le hn)) (Real.exp_pos _).le
      · have exp := Real.add_one_le_exp (Y n)
        linarith only [exp]
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp yNonneg) wNonneg
  exact extend d le_rfl

/-- The free logarithm and speed at a boundary dominate those of the next
dependent node once the leading-chain estimates are in force. Its own
uncapped anchor term contributes positively to both differences.
Source: `02-flags.tex:327–336,449–467`. -/
theorem freeBoundaryTower_gap_lower {C z v T x : ℝ} (hC : 0 ≤ C)
    (zLarge : 4 * C ≤ z) (zOne : 1 ≤ z) (vOne : 1 ≤ v) (target : T ≤ z ^ 2 / 2)
    (offset : 0 ≤ x) (d : ℕ) (f s : ℕ → ℝ)
    (first : f 0 ≤ C * z) (firstRate : s 0 ≤ C * z * v)
    (rateNonneg : ∀ j ≤ d, 0 ≤ s j)
    (step : ∀ j < d, f (j + 1) ≤ C * Real.exp (f j) ∧
      s (j + 1) ≤ C * Real.exp (f j) * s j) :
    let Y := (Real.exp^[d]) (z ^ 2)
    let W := freeBoundaryTowerDerivative z v d
    T ≤ Y ^ 2 + x - f d ∧ T ≤ 2 * Y * W + x - s d := by
  intro Y W
  obtain ⟨fBound, sBound, yLower, wLower⟩ :=
    freeBoundaryTower_dominates_chain hC zLarge zOne vOne d f s first firstRate rateNonneg step
  change f d ≤ Y / 2 at fBound
  change s d ≤ W at sBound
  change z ^ 2 ≤ Y at yLower
  change 2 * z ^ 2 * v ≤ W at wLower
  have yOne : 1 ≤ Y := (one_le_pow₀ zOne).trans yLower
  have ySq : Y ≤ Y ^ 2 := by nlinarith only [mul_nonneg (zero_le_one.trans yOne) (sub_nonneg.mpr yOne)]
  have zLeW : z ^ 2 ≤ W := by
    have increase := mul_le_mul_of_nonneg_left vOne (show 0 ≤ 2 * z ^ 2 by positivity)
    linarith only [increase, wLower, sq_nonneg z]
  have wNonneg : 0 ≤ W := (sq_nonneg z).trans zLeW
  have wScale : 2 * W ≤ 2 * Y * W := by
    nlinarith only [mul_le_mul_of_nonneg_right yOne wNonneg]
  exact ⟨by linarith only [target, offset, fBound, yLower, ySq],
    by linarith only [target, offset, sBound, zLeW, wScale, sq_nonneg z]⟩

#print axioms freeBoundaryTower_hasDerivAt
#print axioms freeBoundaryTower_dominates_chain
#print axioms freeBoundaryTower_gap_lower

end Hilbert16.CleanRoom
