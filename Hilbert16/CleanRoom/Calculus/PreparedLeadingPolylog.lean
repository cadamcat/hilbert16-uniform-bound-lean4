import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
/-! # Real bounds from a separated positive leading term -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- Two-sided bounds at the same positive leading term control the ratio
of the value and speed. The factors also cover the loss from the free
remainder at a saturated boundary. Source: `02-flags.tex:419–424,470–499`. -/
theorem leadingValue_speedBounds {a f v g s : ℝ} (ha : 0 < a) (hv : 1 ≤ v)
    (valueLower : a * Real.exp f / 4 ≤ g) (valueUpper : g ≤ 3 * a * Real.exp f / 2)
    (speedLower : a * (Real.exp f * v) / 4 ≤ s) (speedUpper : s ≤ 3 * a * (Real.exp f * v) / 2) :
    g / 6 ≤ s ∧ s ≤ 6 * v * g := by
  have vNonneg := zero_le_one.trans hv
  have factor : 0 ≤ a * Real.exp f / 4 := by positivity
  have lower := mul_le_mul_of_nonneg_right hv factor
  have upper := mul_le_mul_of_nonneg_right valueLower vNonneg
  exact ⟨by linarith only [lower, valueUpper, speedLower],
    by linarith only [upper, speedUpper]⟩

/-- A fixed real rate bound at the leading child transfers to a power of
the logarithm of the new positive value. The same calculation applies
to a dependent row and to a logarithmic gap whose leading term is
separated. Source: `02-flags.tex:413–424,487–499`. -/
theorem leadingValue_polylogBound {a C f v g s : ℝ} (ha : 0 < a) (Cnonneg : 0 ≤ C)
    (fOne : 1 ≤ f) (gOne : 1 ≤ g) (N : ℕ)
    (child : v ≤ C * f * (1 + Real.log f) ^ N)
    (valueLower : a * Real.exp f / 4 ≤ g) (speedUpper : s ≤ 6 * v * g) :
    s ≤ (6 * C * (1 + |Real.log (a / 4)|) ^ (N + 1)) * g * (1 + Real.log g) ^ (N + 1) := by
  let D := 1 + |Real.log (a / 4)|
  let L := 1 + Real.log g
  have fPos := zero_lt_one.trans_le fOne
  have gPos := zero_lt_one.trans_le gOne
  have aPos : 0 < a / 4 := by positivity
  have Dnonneg : 0 ≤ D := by dsimp only [D]; positivity
  have logG : 0 ≤ Real.log g := Real.log_nonneg gOne
  have Lnonneg : 0 ≤ L := by dsimp only [L]; positivity
  have fact : a / 4 * Real.exp f ≤ g := by linarith only [valueLower]
  have logFact := Real.log_le_log (mul_pos aPos (Real.exp_pos _)) fact
  rw [Real.log_mul aPos.ne' (Real.exp_pos f).ne', Real.log_exp] at logFact
  have fBound : f ≤ D * L := by
    have nonneg := mul_nonneg (abs_nonneg (Real.log (a / 4))) logG
    dsimp only [D, L]
    nlinarith only [logFact, neg_abs_le (Real.log (a / 4)), nonneg]
  have logNonneg : 0 ≤ 1 + Real.log f := by linarith [Real.log_nonneg fOne]
  have logBound : 1 + Real.log f ≤ f := by linarith [Real.log_le_sub_one_of_pos fPos]
  have power : f ^ (N + 1) ≤ (D * L) ^ (N + 1) :=
    pow_le_pow_left₀ fPos.le fBound _
  have speed : v ≤ C * (D * L) ^ (N + 1) := calc
    _ ≤ C * f * (1 + Real.log f) ^ N := child
    _ ≤ C * f * f ^ N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ logNonneg logBound _) (mul_nonneg Cnonneg fPos.le)
    _ = C * f ^ (N + 1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left power Cnonneg
  calc
    _ ≤ 6 * v * g := speedUpper
    _ ≤ (6 * (C * (D * L) ^ (N + 1))) * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left speed (by norm_num)) gPos.le
    _ = _ := by rw [mul_pow]; ring

#print axioms leadingValue_speedBounds
#print axioms leadingValue_polylogBound

end Hilbert16.CleanRoom
