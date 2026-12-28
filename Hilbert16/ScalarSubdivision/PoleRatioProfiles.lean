import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.RationalProfiles
/-! # Exact profile representations of both pole extraction ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def poleDirection (pole : ℂ) : ℂ := pole / (‖pole‖ : ℂ)

theorem poleDirection_polar (pole : ℂ) :
    pole = poleDirection pole * (‖pole‖ : ℂ) := by
  by_cases hp : pole = 0
  · simp [hp, poleDirection]
  · have hn : (‖pole‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hp
    exact (div_mul_cancel₀ pole hn).symm

theorem poleDirection_norm {pole : ℂ} (hp : pole ≠ 0) : ‖poleDirection pole‖ = 1 := by
  rw [poleDirection, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hp)]

def poleProfileUnit (pole : ℂ) (U : ℝ) (large : Bool) : ℂ :=
  if large then poleDirection pole * (U : ℂ) else star (poleDirection pole) / (U : ℂ)

theorem poleRatio_prepared_large (pole : ℂ) (C U : ℝ) (γ : ℚ) (τ u : ℝ)
    (hrep : ‖pole‖ = C * Real.rpow τ (γ : ℝ) * U) :
    poleRatio pole true (u : ℂ) =
      poleProfileUnit pole U true * (poleProfileValue C γ true τ u : ℂ) := by
  rw [poleProfileValue_large]
  change pole / (u : ℂ) = poleDirection pole * (U : ℂ) *
    ((C * Real.rpow τ (γ : ℝ) / u : ℝ) : ℂ)
  calc
    _ = poleDirection pole * (‖pole‖ : ℂ) / (u : ℂ) := by
      conv_lhs => rw [poleDirection_polar pole]
    _ = _ := by rw [hrep]; push_cast; ring

theorem poleRatio_prepared_small (pole : ℂ) (C U : ℝ) (γ : ℚ) {τ : ℝ}
    (hτ : 0 < τ) (u : ℝ) (hp : pole ≠ 0)
    (hrep : ‖pole‖ = C * Real.rpow τ (γ : ℝ) * U) :
    poleRatio pole false (u : ℂ) =
      poleProfileUnit pole U false * (poleProfileValue C γ false τ u : ℂ) := by
  rw [poleProfileValue_small C γ hτ]
  change (u : ℂ) / pole = star (poleDirection pole) / (U : ℂ) *
    ((u / (C * Real.rpow τ (γ : ℝ)) : ℝ) : ℂ)
  have hd : star (poleDirection pole) = (poleDirection pole)⁻¹ :=
    (Complex.inv_eq_conj (poleDirection_norm hp)).symm
  rw [hd]
  calc
    _ = (u : ℂ) / (poleDirection pole * (‖pole‖ : ℂ)) := by
      conv_lhs => rw [poleDirection_polar pole]
    _ = _ := by rw [hrep]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The exact ratios use pure monomials and bounded direction/unit
factors. The large-state identity includes a zero displacement without
division by an active scale. Source: 09-subdivision.tex:213–242. -/
theorem poleRatio_prepared (pole : ℂ) (C U : ℝ) (γ : ℚ) (large : Bool)
    {τ : ℝ} (hτ : 0 < τ) (u : ℝ)
    (hp : large = false → pole ≠ 0)
    (hrep : ‖pole‖ = C * Real.rpow τ (γ : ℝ) * U) :
    poleRatio pole large (u : ℂ) =
      poleProfileUnit pole U large * (poleProfileValue C γ large τ u : ℂ) := by
  cases large
  · exact poleRatio_prepared_small pole C U γ hτ u (hp rfl) hrep
  · exact poleRatio_prepared_large pole C U γ τ u hrep

theorem poleProfileUnit_norm_large {pole : ℂ} (hp : pole ≠ 0) (U : ℝ) :
    ‖poleProfileUnit pole U true‖ = |U| := by
  simp [poleProfileUnit, norm_mul, poleDirection_norm hp]

theorem poleProfileUnit_norm_small {pole : ℂ} (hp : pole ≠ 0) (U : ℝ) :
    ‖poleProfileUnit pole U false‖ = |U|⁻¹ := by
  simp [poleProfileUnit, norm_div, poleDirection_norm hp]

#print axioms poleDirection_polar
#print axioms poleRatio_prepared
#print axioms poleProfileUnit_norm_small

end Hilbert16.ScalarSubdivision
