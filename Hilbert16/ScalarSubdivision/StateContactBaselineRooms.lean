import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ContactBaselineCloseness
import Hilbert16.ScalarSubdivision.ContactBaselineClosenessGoal
import Hilbert16.ScalarSubdivision.ContactBaselineDomains
import Hilbert16.ScalarSubdivision.ContactComplexPowers
/-! # Compact contact baselines inside paired coefficient-state domains -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Contact baselines lie in one compact admissible thickening of the
actual paired input family when their relative width is sufficiently
small. The state is retained exactly. The thickening precedes the width.
Source: 09-subdivision.tex:130–146,384–401. -/
theorem compact_state_contact_baseline_room {n : ℕ}
    {S O : Set (Space n × ℝ)} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (r : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : Set (Space n × ℝ), IsCompact K ∧ K ⊆ O ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
        ∀ B : Space n, ‖B‖ ≤ M → ∀ s y : ℝ, 0 ≤ y → y < η →
          ((fun j => B j * Real.rpow (1 + y) (r j)), s) ∈ S → (B, s) ∈ K := by
  obtain ⟨ρ, hρ, hthick⟩ := hS.exists_cthickening_subset_open hO hSO
  obtain ⟨η, hη, hηhalf, hclose⟩ := contact_baseline_uniform_closeness n r M ρ hM hρ
  refine ⟨Metric.cthickening ρ S, hS.cthickening, hthick, η, hη, hηhalf,
    fun B hB s y hy hyη hactual => ?_⟩
  have hyc : ‖(y : ℂ)‖ < η := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] using hyη
  have hBc : ‖complexify B‖ ≤ M := by rwa [norm_complexify_eq]
  have hp : 0 ≤ 1 + y := by linarith
  have h := hclose (complexify B) hBc (y : ℂ) hyc
  have heq : (fun j => complexify B j * contactComplexPower (r j) (y : ℂ)) - complexify B =
      complexify ((fun j => B j * Real.rpow (1 + y) (r j)) - B) := by
    funext j
    simp only [Pi.sub_apply]
    rw [contactComplexPower_real (r j) y hp]
    simp only [Pi.sub_apply, complexify, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [heq, norm_complexify_eq] at h
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨((fun j => B j * Real.rpow (1 + y) (r j)), s), hactual, ?_⟩
  rw [dist_prod_same_right, dist_eq_norm]
  simpa only [norm_sub_rev] using h

#print axioms compact_state_contact_baseline_room

end Hilbert16.ScalarSubdivision
