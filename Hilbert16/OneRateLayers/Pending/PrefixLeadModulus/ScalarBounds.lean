import Hilbert16.Blueprint.FlagGeometry
/-! # Scalar estimates for a recovered leading logarithm -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

/-- A positive linear lower bound for the logarithm of a modulus absorbs its
own scale, beyond a fixed threshold. -/
theorem endpoint_exp_absorbs (a B δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, M ≤ x → x ≤ δ * Real.exp (a * x - B) := by
  let M := 4 * Real.exp B / (δ * a ^ 2)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro x hx
  have hx0 : 0 < x := hM.trans_le hx
  have hax : 0 ≤ a * x / 2 := by positivity
  have ht := Real.add_one_le_exp (a * x / 2)
  have hsq : (a * x / 2) ^ 2 ≤ Real.exp (a * x) := by
    have h1 : a * x / 2 ≤ Real.exp (a * x / 2) := by linarith
    have h2 := sq_le_sq₀ hax (Real.exp_pos _).le |>.mpr h1
    rw [← Real.exp_nat_mul] at h2
    convert h2 using 1 <;> congr 1 <;> norm_num <;> ring
  have hlarge : 4 * Real.exp B ≤ x * (δ * a ^ 2) :=
    (div_le_iff₀ (by positivity)).mp hx
  have hlarge' := mul_le_mul_of_nonneg_right hlarge hx0.le
  have hsq' := mul_le_mul_of_nonneg_left hsq hδ.le
  have hfinal : x * Real.exp B ≤ δ * Real.exp (a * x) := by
    nlinarith
  rw [Real.exp_sub, ← mul_div_assoc]
  exact (le_div_iff₀ (Real.exp_pos B)).mpr hfinal

/-- An arbitrarily small fixed error in an inverse logarithm, even together
with any fixed positive reference gap, does not imply absorption of an early
scale. This is a scalar implication, without a path or room hypothesis. -/
theorem fixed_angular_error_not_enough (ε G B δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ B < Real.log R ∧ B < R - G ∧
      δ * Real.exp (Real.exp (-ε) * R) < Real.exp (R - G) := by
  let q := 1 - Real.exp (-ε)
  have hq : 0 < q := by
    dsimp [q]
    have he : Real.exp (-ε) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]
      linarith
    linarith
  let R := max (max (Real.exp B + 1) (B + G + 1)) ((G + Real.log δ + 1) / q)
  have hRexp : Real.exp B + 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRG : B + G + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRratio : (G + Real.log δ + 1) / q ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith [Real.exp_pos B]
  refine ⟨R, hR0, ?_, by linarith, ?_⟩
  · exact (Real.lt_log_iff_exp_lt hR0).mpr (by linarith)
  · have hRq : G + Real.log δ + 1 ≤ R * q := (div_le_iff₀ hq).mp hRratio
    have hexp : Real.log δ + Real.exp (-ε) * R < R - G := by
      dsimp [q] at hRq
      nlinarith
    have h := Real.exp_lt_exp.mpr hexp
    rwa [Real.exp_add, Real.exp_log hδ] at h

end Hilbert16.OneRateLayers.PrefixLeadModulus
