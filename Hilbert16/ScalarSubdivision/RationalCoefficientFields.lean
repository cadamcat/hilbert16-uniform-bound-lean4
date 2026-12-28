import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.CompactAnalyticFields
/-! # Joint rational fields with analytic prepared coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- An analytic coefficient representation supplies a bounded joint
rational field near any compact regular baseline. Regularity is imposed
on paired coefficient-state data. Source: 09-subdivision.tex:384–401,433–450. -/
theorem exists_rationalCoefficientField {N : ℕ} (M q : ℕ)
    {U : Set (ComplexSpace N)} (hU : IsOpen U)
    (f : ComplexSpace N → ComplexSpace ((M + 1) + (q + 1) + 1))
    (hf : AnalyticOnNhd ℂ f U)
    (realMap : Space N → Space ((M + 1) + (q + 1) + 1))
    (hreal : ∀ x, complexify x ∈ U → f (complexify x) = complexify (realMap x))
    {K : Set (Space N)} (hK : IsCompact K)
    (hKU : ∀ x ∈ K, complexify x ∈ U)
    (hden : ∀ x ∈ K, rationalStateDenominator M q (f (complexify x)) ≠ 0) :
    ∃ E : BoundedAnalyticField N,
      E.value = (fun z => rationalStateFunction M q (f z)) ∧
      (∀ z ∈ E.domain, z ∈ U ∧ rationalStateDenominator M q (f z) ≠ 0) ∧
      (∀ x ∈ K, complexify x ∈ E.domain) ∧
      ∀ x, complexify x ∈ U →
        E.realValue x = (rationalStateFunction M q (complexify (realMap x))).re := by
  let V := {z | z ∈ U ∧ f z ∈ rationalStateDomain M q}
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU (rationalStateDomain_open M q)
  have hF : AnalyticOnNhd ℂ (fun z => rationalStateFunction M q (f z)) V :=
    fun z hz => (rationalStateFunction_analytic M q _ hz.2).comp (hf z hz.1)
  have hr : ∀ x, complexify x ∈ V →
      (rationalStateFunction M q (f (complexify x))).im = 0 := by
    intro x hx
    rw [hreal x hx.1]
    exact rationalStateFunction_real M q (realMap x)
  obtain ⟨E, hE, hEV, hKE⟩ := exists_boundedAnalyticField_on_compact hV _ hF hr hK
    (fun x hx => ⟨hKU x hx, hden x hx⟩)
  refine ⟨E, hE, hEV, hKE, ?_⟩
  intro x hx
  change (E.value (complexify x)).re = _
  simp only [hE, hreal x hx]

#print axioms exists_rationalCoefficientField

end Hilbert16.ScalarSubdivision
