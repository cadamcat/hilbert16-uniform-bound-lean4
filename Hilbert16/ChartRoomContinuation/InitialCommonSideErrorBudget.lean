import Hilbert16.ChartRoomContinuation.InitialSidePerturbationBudget
/-! # A common error budget for a corrected side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

/-- A common reference floor makes the dependent-scale contribution
smaller than the first-level barrier and than the displacement budget
for an admissible buffer of power at most six.
Source: `02-flags.tex:409–424,602–634`. -/
theorem initialCommonSide_error_budget_exists
    {W M cMax : ℝ} (constantMax : 0 < cMax) :
    ∃ floor : ℝ, ∀ {f c Λ ε e shift : ℝ} {n : ℕ},
      floor ≤ f → 0 < c → c ≤ cMax → 4 ≤ c → 0 < Λ → 0 < ε →
      Λ ≤ ε * f ^ 2 / 2000 → 2 ≤ n → n ≤ 6 → e ≤ 1 / 100 → |shift| ≤ 1 / 100 →
      let E := e + 2 * W * M * Real.exp (f / 2 + 1)
      E < Real.exp f * (ε / (2 * Λ)) / 2 ∧
        (E + |shift|) / ((9 / 10) * (Real.exp f * Λ)) ≤ 2 / (c * Λ * (1 + f) ^ n) := by
  obtain ⟨floor, h⟩ := initialSide_half_exponential_budget_exists
    (C := 2 * W * M) (D := 1) zero_le_one
    (div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) constantMax)) 6
  refine ⟨max 1 floor, ?_⟩
  intro f c Λ ε e shift n late cPositive cLe cLarge rate angle rateBound nTwo nSix eSmall shiftSmall E
  have large : 1 ≤ f := (le_max_left _ _).trans late
  have eAbs : E + |shift| ≤ 2 * W * M * Real.exp (f / 2 + 1) + 1 := by
    change e + _ + |shift| ≤ _
    linarith only [eSmall, shiftSmall]
  have threshold := h f ((le_max_right _ _).trans late)
  have fOne : 1 ≤ 1 + f := by linarith only [large]
  have den : 0 < (1 + f) ^ n := pow_pos (zero_lt_one.trans_le fOne) _
  have small : E + |shift| < Real.exp f / (4 * c * (1 + f) ^ n) := by
    apply (eAbs.trans_lt threshold).trans_le
    rw [show (1 / (4 * cMax)) * Real.exp f / (1 + f) ^ 6 =
        Real.exp f / ((4 * cMax) * (1 + f) ^ 6) by
      rw [div_mul_eq_mul_div₀, one_mul, div_div]]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left cLe (by norm_num))
        (pow_le_pow_right₀ fOne nSix) den.le (by positivity))
  have floorPow : f ^ 2 ≤ (1 + f) ^ n :=
    (pow_le_pow_left₀ (zero_le_one.trans large) (by linarith only [large]) 2).trans
      (pow_le_pow_right₀ fOne nTwo)
  have relative : Real.exp f / (4 * c * (1 + f) ^ n) ≤ Real.exp f * (ε / (2 * Λ)) / 2 := by
    rw [← mul_div_assoc, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have normalized : Λ ≤ ε * c * (1 + f) ^ n := by
      have compare := mul_le_mul_of_nonneg_left floorPow angle.le
      have enlarge := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ c by linarith only [cLarge]) (mul_nonneg angle.le den.le)
      nlinarith only [rateBound, compare, enlarge, mul_nonneg angle.le (sq_nonneg f)]
    nlinarith only [mul_le_mul_of_nonneg_left normalized (Real.exp_pos f).le]
  refine ⟨(le_add_of_nonneg_right (abs_nonneg shift)).trans_lt (small.trans_le relative), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (9 / 10 : ℝ) * (Real.exp f * Λ))).mpr
  refine small.le.trans ?_
  have eq : 2 / (c * Λ * (1 + f) ^ n) * ((9 / 10) * (Real.exp f * Λ)) =
      (9 / 5) * Real.exp f / (c * (1 + f) ^ n) := by
    field_simp
    <;> ring
  rw [eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have nonneg : 0 ≤ Real.exp f * (c * (1 + f) ^ n) := by positivity
  nlinarith only [nonneg]

#print axioms initialCommonSide_error_budget_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
