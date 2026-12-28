import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Absorbing the old side deficit with the fourth-power margin -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

/-- When the original side power is at most three, the side-width deficit
decays by an extra power of the logarithm relative to the gain in the real
barrier. Source `02-flags.tex:602–619,659–697` and
`04-calculus.tex:795–812`. -/
theorem initialAboveSide_deficit_le_fourth_power_gain
    {f e M K : ℝ} {p : ℕ} (fLarge : 1 ≤ f) (smallPower : K ≤ 3)
    (buffer : K + 2 ≤ (p : ℝ)) (error : e ≤ 1)
    (separation : 32 * M ≤ 1 + f) (exponential : 32 * (1 + f) ^ 4 ≤ Real.exp f) :
    e + M * Real.exp f / (1 + f) ^ p ≤ Real.exp f / (16 * (1 + f) ^ (K + 1)) := by
  let F := 1 + f
  let X := F ^ (K + 1)
  have fOne : 1 ≤ F := by dsimp only [F]; linarith only [fLarge]
  have fPos := zero_lt_one.trans_le fOne
  have xPos : 0 < X := Real.rpow_pos_of_pos fPos _
  have pPos : 0 < F ^ p := pow_pos fPos _
  have poly : X ≤ F ^ 4 := by
    rw [← Real.rpow_natCast F 4]
    exact Real.rpow_le_rpow_of_exponent_le fOne (by norm_num; linarith only [smallPower])
  have one : 1 ≤ Real.exp f / (32 * X) := by
    apply (le_div_iff₀ (by positivity : 0 < 32 * X)).mpr
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left poly (by norm_num : (0 : ℝ) ≤ 32)).trans exponential
  have powStep : X * F ≤ F ^ p := by
    change F ^ (K + 1) * F ≤ F ^ p
    rw [← Real.rpow_add_one fPos.ne', ← Real.rpow_natCast F p]
    exact Real.rpow_le_rpow_of_exponent_le fOne (by linarith only [buffer])
  have factor : 32 * X * M ≤ F ^ p := by
    calc
      _ = X * (32 * M) := by ring
      _ ≤ X * F := mul_le_mul_of_nonneg_left separation xPos.le
      _ ≤ _ := powStep
  have width : M * Real.exp f / F ^ p ≤ Real.exp f / (32 * X) := by
    rw [div_le_div_iff₀ pPos (by positivity)]
    have h := mul_le_mul_of_nonneg_right factor (Real.exp_pos f).le
    nlinarith only [h]
  have sum : e + M * Real.exp f / F ^ p ≤ 2 * (Real.exp f / (32 * X)) := by
    linarith only [error, one, width]
  change e + M * Real.exp f / F ^ p ≤ Real.exp f / (16 * X)
  convert sum using 1
  field_simp [xPos.ne']
  <;> ring

#print axioms initialAboveSide_deficit_le_fourth_power_gain

end Hilbert16.FramePolynomial.ChartRoomAssembly
