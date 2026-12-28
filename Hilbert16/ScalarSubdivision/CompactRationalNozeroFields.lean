import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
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

/-- Nonvanishing of the numerator on a compact regular baseline gives
the terminal field and a fixed positive margin before any later profile
smallness is selected. Source: 09-subdivision.tex:384–401. -/
theorem exists_boundedRationalNozeroField (M q : ℕ)
    {K : Set (Space ((M + 1) + (q + 1) + 1))} (hK : IsCompact K)
    (hden : ∀ x ∈ K, rationalStateDenominator M q (complexify x) ≠ 0)
    (hnum : ∀ x ∈ K, rationalStateNumerator M q (complexify x) ≠ 0) :
    ∃ E : BoundedAnalyticField ((M + 1) + (q + 1) + 1),
      E.value = rationalStateFunction M q ∧ E.domain ⊆ rationalStateDomain M q ∧
        (∀ x ∈ K, complexify x ∈ E.domain) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ |E.realValue x| := by
  obtain ⟨E, hE, hdomain, hKD⟩ := exists_boundedRationalStateField M q hK hden
  obtain ⟨c, hc, hmargin⟩ := compact_real_field_nozero_margin E hK hKD (by
    intro x hx
    rw [hE, rationalStateFunction]
    exact div_ne_zero (hnum x hx) (hden x hx))
  exact ⟨E, hE, hdomain, hKD, c, hc, hmargin⟩

#print axioms compact_real_field_nozero_margin
#print axioms exists_boundedRationalNozeroField

end Hilbert16.ScalarSubdivision
