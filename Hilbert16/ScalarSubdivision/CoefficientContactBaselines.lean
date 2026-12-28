import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactBaselineDomains
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactPowerBounds
/-! # Compact contact baselines for prepared unit arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

/-- The compact baseline family and its admissible width depend only on
the unit domain and exponent list. Individual coefficients and baselines
are chosen afterwards. Source: 09-subdivision.tex:130–146,243–261. -/
theorem ComplexStrongUnits.exists_coefficientContactBaselines
    {s n : ℕ} {U : Fin s → Space n → ℝ} (E : ComplexStrongUnits U) (r : Fin n → ℝ) :
    ∃ S : Set (Space n), IsCompact S ∧
      (∀ B ∈ S, complexify B ∈ E.domain) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
        ∀ (b : Fin n → ℝ) (t θ : ℝ), 0 < t → 0 < θ → θ / t < η →
          (fun k => b k * Real.rpow (t + θ) (r k)) ∈ argumentCube n →
          (fun k => b k * Real.rpow t (r k)) ∈ S := by
  obtain ⟨K, hK, hb⟩ := contact_baseline_coefficients_bound r
  have hKnonneg : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨S, hS, hSD, η, hη, hηhalf, hmem⟩ :=
    E.exists_contact_baseline_domain r hKnonneg
  refine ⟨S, hS, hSD, η, hη, hηhalf, fun b t θ ht hθ hy hcube => ?_⟩
  have hyone : θ / t ≤ 1 := (hy.trans_le hηhalf).le.trans (by norm_num)
  have hnorm : ‖fun k => b k * Real.rpow t (r k)‖ ≤ K := by
    apply (pi_norm_le_iff_of_nonneg hKnonneg).mpr
    intro k
    simpa only [Real.norm_eq_abs, mul_one] using
      (hb k (b k) t θ ht hθ hyone).trans
        (mul_le_mul_of_nonneg_left (hcube k) hKnonneg)
  apply hmem _ hnorm (θ / t) (div_pos hθ ht).le hy
  have heq : (fun k => b k * Real.rpow t (r k) * Real.rpow (1 + θ / t) (r k)) =
      (fun k => b k * Real.rpow (t + θ) (r k)) := by
    funext k
    simp only [Real.rpow_eq_pow]
    rw [mul_assoc, ← Real.mul_rpow ht.le (by positivity), ← contact_clock_factorization ht]
  rwa [heq]

#print axioms ComplexStrongUnits.exists_coefficientContactBaselines

end Hilbert16.ScalarSubdivision
