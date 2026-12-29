import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
/-! # Fixed nozero margins for compact rational coefficient-state families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem compact_real_field_nozero_margin {N : ℕ} (E : BoundedAnalyticField N)
    {K : Set (Space N)} (hK : IsCompact K) (hKD : ∀ x ∈ K, complexify x ∈ E.domain)
    (hnonzero : ∀ x ∈ K, E.value (complexify x) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ |E.realValue x| := by
  have hcont : ContinuousOn (fun x => |E.realValue x|) K :=
    fun x hx => ((boundedField_realValue_analytic E x (hKD x hx)).continuousAt.abs).continuousWithinAt
  have hpositive (x : Space N) (hx : x ∈ K) : 0 < |E.realValue x| := by
    apply abs_pos.mpr
    intro hz
    apply hnonzero x hx
    apply Complex.ext
    · exact hz
    · exact E.real_values x (hKD x hx)
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcont
    exact ⟨|E.realValue x|, hpositive x hx, fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

end Hilbert16.ScalarSubdivision
