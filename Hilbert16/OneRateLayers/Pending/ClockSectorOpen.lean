import Hilbert16.OneRateLayers.PassageSetup
/-!
# The logarithmic clock sector is open
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `{q | T < re q}` is open. Since `0 ≤ T`, the sector avoids `0`; on `{q | q ≠ 0}` (open) the map `q ↦ re q - κ * log ‖q‖` is continuous (`Real.continuousAt_log`, `norm_ne_zero_iff`). Write the sector as `{q | T < re q} ∩ ({q | q ≠ 0} ∩ preimage)` and use `ContinuousOn.isOpen_inter_preimage`. -/
/-- The logarithmic clock sector is open. -/
theorem isOpen_clockSector {T κ : ℝ} (hT : 0 ≤ T) : IsOpen (clockSector T κ) := by
  let f : ℂ → ℝ := fun q => q.re - κ * Real.log ‖q‖
  have hcont : ContinuousOn f {q : ℂ | q ≠ 0} := by
    intro q hq
    have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z‖) q :=
      (Real.continuousAt_log hnorm).comp continuous_norm.continuousAt
    exact (Complex.continuous_re.continuousAt.sub
      ((continuousAt_const : ContinuousAt (fun _ : ℂ => κ) q).mul hlog)).continuousWithinAt
  have hD : IsOpen {q : ℂ | q ≠ 0} := by
    have hnorm : IsOpen {q : ℂ | (0 : ℝ) < ‖q‖} :=
      isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) continuous_norm
    simpa only [norm_pos_iff] using hnorm
  have hrest : IsOpen ({q : ℂ | q ≠ 0} ∩ f ⁻¹' Set.Ioi (0 : ℝ)) :=
    hcont.isOpen_inter_preimage hD isOpen_Ioi
  have hfirst : IsOpen {q : ℂ | T < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have heq : clockSector T κ =
      {q : ℂ | T < q.re} ∩ ({q : ℂ | q ≠ 0} ∩ f ⁻¹' Set.Ioi (0 : ℝ)) := by
    ext q
    constructor
    · intro hq
      change T < q.re ∧ κ * Real.log ‖q‖ < q.re at hq
      have hqpos : 0 < q.re := lt_of_le_of_lt hT hq.1
      have hq0 : q ≠ 0 := by
        intro hzero
        subst q
        simp only [Complex.zero_re] at hqpos
        exact (lt_irrefl 0 hqpos)
      refine ⟨hq.1, hq0, ?_⟩
      change 0 < f q
      change 0 < q.re - κ * Real.log ‖q‖
      linarith
    · rintro ⟨hqre, hq0, hqf⟩
      change 0 < f q at hqf
      change 0 < q.re - κ * Real.log ‖q‖ at hqf
      change T < q.re ∧ κ * Real.log ‖q‖ < q.re
      exact ⟨hqre, by linarith⟩
  rw [heq]
  exact hfirst.inter hrest

end Hilbert16.OneRateLayers
