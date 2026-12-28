import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.ThicknessEstimate
/-! # The inverse bound through the regular physical change

The back reading of a regular derivative coordinate is computed
from the original physical coordinates. Its bounded derivative
transfers the inverse loss of the lifted square problem to the
original physical square problem.
Source: `05-elimination.tex:184–201,319–352,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A bounded linear back reading transfers the inverse estimate
of the composite map to the physical square map. -/
theorem inverse_of_composed_reading {N M : ℕ}
    (f : Space N →L[ℝ] Space N) (g : Space N →L[ℝ] Space M)
    (inv : (g ∘L f).IsInvertible) :
    f.IsInvertible ∧ ‖f.inverse‖ ≤ ‖(g ∘L f).inverse‖ * ‖g‖ := by
  refine inverse_of_lower_bound f (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  calc
    ‖v‖ = ‖(g ∘L f).inverse ((g ∘L f) v)‖ := by rw [inv.inverse_apply_self]
    _ ≤ ‖(g ∘L f).inverse‖ * ‖(g ∘L f) v‖ := (g ∘L f).inverse.le_opNorm _
    _ ≤ ‖(g ∘L f).inverse‖ * (‖g‖ * ‖f v‖) :=
      mul_le_mul_of_nonneg_left (g.le_opNorm (f v)) (norm_nonneg _)
    _ = _ := by ring

/-- The inverse power loss is unchanged when the local square
factors through the physical one by a uniformly bounded smooth
back reading on their actual germs. -/
theorem physical_inverse_of_local_reading {N M loss : ℕ}
    (physical : ℕ → Space N → Space N) (localSquare : ℕ → Space N → Space M)
    (back : ℕ → Space N → Space M) (point : ℕ → Space N) (ρ : ℕ → ℝ)
    (smooth : ∀ᶠ i in atTop, DifferentiableAt ℝ (physical i) (point i))
    (reading : ∀ᶠ i in atTop, localSquare i =ᶠ[𝓝 (point i)] back i ∘ physical i)
    (uniform : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ (back i) (physical i (point i)) ∧
        ‖fderiv ℝ (back i) (physical i (point i))‖ ≤ B)
    (condition : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      (fderiv ℝ (localSquare i) (point i)).IsInvertible ∧
        ‖(fderiv ℝ (localSquare i) (point i)).inverse‖ ≤ K * (ρ i ^ loss)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      (fderiv ℝ (physical i) (point i)).IsInvertible ∧
        ‖(fderiv ℝ (physical i) (point i)).inverse‖ ≤ C * (ρ i ^ loss)⁻¹ := by
  obtain ⟨B,hB,backBound⟩ := uniform
  obtain ⟨K,hK,localBound⟩ := condition
  refine ⟨K*B,mul_pos hK hB,?_⟩
  filter_upwards [smooth,reading,backBound,localBound] with i dp read db dl
  have chain := db.1.hasFDerivAt.comp (point i) dp.hasFDerivAt
  have eq := (chain.congr_of_eventuallyEq read).fderiv
  have inv := dl.1
  rw [eq] at inv
  obtain ⟨invertible,paid⟩ := inverse_of_composed_reading _ _ inv
  refine ⟨invertible,?_⟩
  rw [← eq] at paid
  calc
    _ ≤ ‖(fderiv ℝ (localSquare i) (point i)).inverse‖ *
          ‖fderiv ℝ (back i) (physical i (point i))‖ := paid
    _ ≤ (K * (ρ i ^ loss)⁻¹) * B :=
      mul_le_mul dl.2 db.2 (norm_nonneg _) ((norm_nonneg _).trans dl.2)
    _ = _ := by ring

#print axioms inverse_of_composed_reading
#print axioms physical_inverse_of_local_reading

end Hilbert16.CleanRoom
