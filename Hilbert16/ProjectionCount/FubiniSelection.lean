import Mathlib.MeasureTheory.Measure.Prod
/-!
# Almost-everywhere sections of null sets

A null set in a product measure has null sections for almost every point in
the second factor.
-/

namespace Hilbert16.ProjectionCount

open MeasureTheory

/-- For almost every second coordinate, a product-null set has a null section
in the first coordinate. -/
theorem ae_sections_of_prod_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (s : Set (α × β)) (hs : MeasurableSet s) (hnull : μ.prod ν s = 0) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∉ s := by
  have hnullSwap : ν.prod μ (Prod.swap ⁻¹' s) = 0 := by
    have hdouble : Prod.swap ⁻¹' (Prod.swap ⁻¹' s) = s := by
      ext z
      simp
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurable_swap hs)]
    rw [hdouble]
    exact hnull
  have hnot : ∀ᵐ z ∂ν.prod μ, z ∉ Prod.swap ⁻¹' s := by
    rw [ae_iff]
    simpa [hnullSwap]
  filter_upwards [Measure.ae_ae_of_ae_prod hnot] with y hy
  filter_upwards [hy] with x hx
  simpa [Set.mem_preimage] using hx

end Hilbert16.ProjectionCount
