import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CompactProfileRooms
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ContactBaselineCloseness
import Hilbert16.ScalarSubdivision.ContactBaselineClosenessGoal
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Compact contact baselines inside the actual unit domain -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

theorem norm_complexify_eq {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

/-- First choose a compact thickening of the whole real cube inside the
actual common unit domain. Source: 09-subdivision.tex:138–146. -/
theorem ComplexStrongUnits.exists_real_cube_thickening {n N : ℕ} {U : Fin N → Space n → ℝ}
    (E : ComplexStrongUnits U) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (Metric.cthickening ρ (argumentCube n)) ∧
      ∀ y ∈ Metric.cthickening ρ (argumentCube n), complexify y ∈ E.domain := by
  have hS := argumentCube_isCompact n
  obtain ⟨ρ, hρ, hsub⟩ := hS.exists_cthickening_subset_open
    (E.domain_open.preimage (complexify_continuous n)) (fun y hy => E.cube ⟨y, hy, rfl⟩)
  exact ⟨ρ, hρ, hS.cthickening, hsub⟩

/-- A uniform contact-power perturbation places every actual baseline
in one compact admissible family, before any individual baseline or bin
is selected. Source: 09-subdivision.tex:130–146. -/
theorem ComplexStrongUnits.exists_contact_baseline_domain_of_closeness
    (hclose : ContactBaselineClosenessStatement) {n N : ℕ} {U : Fin N → Space n → ℝ}
    (E : ComplexStrongUnits U) (r : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ S : Set (Space n), IsCompact S ∧
      (∀ B ∈ S, complexify B ∈ E.domain) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
        ∀ B : Space n, ‖B‖ ≤ M → ∀ y : ℝ, 0 ≤ y → y < η →
          (fun j => B j * Real.rpow (1 + y) (r j)) ∈ argumentCube n → B ∈ S := by
  obtain ⟨ρ, hρ, hS, hSD⟩ := E.exists_real_cube_thickening
  obtain ⟨η, hη, hηhalf, hb⟩ := hclose n r M ρ hM hρ
  refine ⟨Metric.cthickening ρ (argumentCube n), hS, hSD, η, hη, hηhalf,
    fun B hB y hy hyη hY => ?_⟩
  have hyc : ‖(y : ℂ)‖ < η := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    using hyη
  have hB' : ‖complexify B‖ ≤ M := by rwa [norm_complexify_eq]
  have hp : 0 ≤ 1 + y := by linarith
  have h := hb (complexify B) hB' (y : ℂ) hyc
  have heq : (fun j => complexify B j * contactComplexPower (r j) (y : ℂ)) - complexify B =
      complexify ((fun j => B j * Real.rpow (1 + y) (r j)) - B) := by
    ext j
    simp only [Pi.sub_apply]
    rw [contactComplexPower_real (r j) y hp]
    simp only [Pi.sub_apply, complexify, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [heq, norm_complexify_eq] at h
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨_, hY, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using h

theorem ComplexStrongUnits.exists_contact_baseline_domain
    {n N : ℕ} {U : Fin N → Space n → ℝ}
    (E : ComplexStrongUnits U) (r : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ S : Set (Space n), IsCompact S ∧
      (∀ B ∈ S, complexify B ∈ E.domain) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
        ∀ B : Space n, ‖B‖ ≤ M → ∀ y : ℝ, 0 ≤ y → y < η →
          (fun j => B j * Real.rpow (1 + y) (r j)) ∈ argumentCube n → B ∈ S :=
  E.exists_contact_baseline_domain_of_closeness contact_baseline_uniform_closeness r hM

#print axioms norm_complexify_eq
#print axioms ComplexStrongUnits.exists_real_cube_thickening
#print axioms ComplexStrongUnits.exists_contact_baseline_domain_of_closeness
#print axioms ComplexStrongUnits.exists_contact_baseline_domain

end Hilbert16.ScalarSubdivision
