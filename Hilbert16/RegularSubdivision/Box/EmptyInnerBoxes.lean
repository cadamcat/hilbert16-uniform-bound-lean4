import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedRetentionExclusion
/-! # Lower-order boxes on empty comparable-slope pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {R : ScalarIdentityPiece A}

/-- Changing the jet order on an empty physical region preserves the
analytic extension and its disk. Source: 09-subdivision.tex:527–550. -/
def UniformBoxForm.reorderEmpty_reg (F : UniformBoxForm R) (hempty : R.region = ∅)
    (n : ℕ) : UniformBoxForm R :=
  { F with
    order := n
    estimates := by
      intro x hx
      simp only [hempty, mem_empty_iff_false] at hx }

/-- Under the inherited-bound slope exclusion, a comparable child has
empty physical region. Every continuing child can therefore carry a
lower-order or first-order box. Source: 09-subdivision.tex:527–550. -/
theorem exists_lowerOrderBox_of_excluded_retention_reg (F : UniformBoxForm R)
    {n : ℕ} {ρ : Space (a + 2) → ℝ} {α β : ℝ} (hα : 0 < α)
    (hcase : InnerBoxRegimeAlternative_reg F n ρ α β)
    (hρ : ∀ x ∈ R.region, ρ x = 0 ∨ 2 * β < ρ x) :
    ∃ G : UniformBoxForm R, G.radius = F.radius ∧ (G.order = n ∨ G.order = 1) := by
  rcases hcase with ⟨hn, _⟩ | ⟨h1, _⟩ | ⟨_, _, hbd⟩
  · exact ⟨F, rfl, Or.inl hn⟩
  · exact ⟨F, rfl, Or.inr h1⟩
  · have hempty : R.region = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact not_bounded_slope_of_zero_or_large_reg (half_pos hα) (hρ x hx)
        ⟨(hbd x hx).1.le, (hbd x hx).2.le⟩
    exact ⟨UniformBoxForm.reorderEmpty_reg F hempty n, rfl, Or.inl rfl⟩

#print axioms UniformBoxForm.reorderEmpty_reg
#print axioms exists_lowerOrderBox_of_excluded_retention_reg

end Hilbert16.ScalarSubdivision
