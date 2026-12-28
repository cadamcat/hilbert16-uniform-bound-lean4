import Hilbert16.Blueprint.Controls
import Hilbert16.ScalarSubdivision.ContactBaselineClosenessGoal
import Hilbert16.ScalarSubdivision.ContactComplexPowers
noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem contact_baseline_uniform_closeness : ContactBaselineClosenessStatement := by
  intro N r M ε hM hε
  have hden : 0 < M + 1 := by linarith
  have htol : 0 < ε / (M + 1) := div_pos hε hden
  obtain ⟨ρ, hρ, hρhalf, hclose⟩ := contactComplexPowers_close r htol
  let η : ℝ := min ρ (1 / 2)
  refine ⟨η, lt_min hρ (by norm_num), min_le_right _ _, ?_⟩
  intro B hB z hz
  apply (pi_norm_lt_iff hε).mpr
  intro j
  have hzρ : ‖z‖ < ρ := hz.trans_le (min_le_left _ _)
  have hpower : ‖contactComplexPower (r j) z - 1‖ < ε / (M + 1) :=
    hclose z hzρ j
  have hcoord : ‖B j‖ ≤ M := (norm_le_pi_norm B j).trans hB
  calc
    ‖((fun k => B k * contactComplexPower (r k) z) - B) j‖ =
        ‖B j‖ * ‖contactComplexPower (r j) z - 1‖ := by
          rw [Pi.sub_apply]
          rw [← norm_mul]
          congr 1
          ring
    _ ≤ M * ‖contactComplexPower (r j) z - 1‖ :=
      mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
    _ ≤ (M + 1) * ‖contactComplexPower (r j) z - 1‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hden).mp hpower

#print axioms Hilbert16.ScalarSubdivision.contact_baseline_uniform_closeness

end Hilbert16.ScalarSubdivision
