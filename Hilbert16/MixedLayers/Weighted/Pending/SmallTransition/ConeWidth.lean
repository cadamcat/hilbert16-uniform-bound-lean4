import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# The angular width of a cone
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/-- The angular width of the cone sector lies in `(0, π)`. -/
theorem arg_div_mem_Ioo_of_cone (u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) :
    0 < arg (w / u) ∧ arg (w / u) < Real.pi := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huw
  have hpos : (0 : ℝ) < (normSq u)⁻¹ := inv_pos.2 (normSq_pos.2 hu)
  have him : (starRingEnd ℂ u * w).im ≠ 0 := huw.ne'
  have key : w / u = (starRingEnd ℂ u * w) * (((normSq u)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, inv_def]
    ring
  rw [key, arg_mul_real hpos]
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 huw.le) ?_, arg_lt_pi_iff.2 (Or.inr him)⟩
  intro h
  exact him (arg_eq_zero_iff.1 h.symm).2

end Hilbert16.MixedLayers
