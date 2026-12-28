import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ContactAnalyticField
/-! # Bounded analytic fields near compact real argument families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A joint analytic function has a bounded analytic restriction on a
neighborhood of any compact admissible real baseline. Its value remains
the original function. Source: 09-subdivision.tex:384–401,433–450. -/
theorem exists_boundedAnalyticField_on_compact {N : ℕ}
    {U : Set (ComplexSpace N)} (hU : IsOpen U) (F : ComplexSpace N → ℂ)
    (hF : AnalyticOnNhd ℂ F U)
    (hreal : ∀ x, complexify x ∈ U → (F (complexify x)).im = 0)
    {K : Set (Space N)} (hK : IsCompact K)
    (hKU : ∀ x ∈ K, complexify x ∈ U) :
    ∃ E : BoundedAnalyticField N, E.value = F ∧ E.domain ⊆ U ∧
      ∀ x ∈ K, complexify x ∈ E.domain := by
  have hC := hK.image (complexify_continuous N)
  have hCU : complexify '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKU x hx
  obtain ⟨O, hCO, hO, hb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hC
      (fun x hx => (hF x (hCU hx)).continuousAt)
  obtain ⟨L, hL⟩ := hb.exists_norm_le
  exact ⟨{
    domain := O ∩ U
    domain_open := hO.inter hU
    value := F
    analytic := fun x hx => hF x hx.2
    bound := max 1 L
    bound_positive := zero_lt_one.trans_le (le_max_left _ _)
    bounded := fun x hx => (hL _ ⟨x, hx.1, rfl⟩).trans (le_max_right _ _)
    real_values := fun x hx => hreal x hx.2 },
    rfl, fun _ hx => hx.2, fun x hx => ⟨hCO ⟨x, hx, rfl⟩, hKU x hx⟩⟩

#print axioms exists_boundedAnalyticField_on_compact

end Hilbert16.ScalarSubdivision
