import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.Blueprint.Controls
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–753,1368–1400`.

Take the continuous complex linear equivalence to Fin(finrank C E)->C from the finite-dimensional basis equivFunL. Pull U and every summand back by its inverse; hPi supplies analyticity and the scalar sum bound. Compose with the equivalence to return to E. Scalar norm bounds are unchanged by this coordinate transfer. Constants: hPi is an explicit input, so this adapter has no pending proof dependency; domain E may be the product MixedCoefficientPoint. -/
theorem normalSeries_finiteDimensional_analytic_bound {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hPi : ∀ (d : ℕ) (U : Set (ComplexSpace d)) (hU : IsOpen U)
      (f : I → ComplexSpace d → ℂ) (v : I → ℝ), Summable v → (∀ i, 0 ≤ v i) →
      (∀ i, AnalyticOnNhd ℂ (f i) U) → (∀ i x, x ∈ U → ‖f i x‖ ≤ v i) →
      AnalyticOnNhd ℂ (fun x => ∑' i : I, f i x) U ∧
        ∀ x ∈ U, ‖∑' i : I, f i x‖ ≤ ∑' i : I, v i)
    {U : Set E} (hU : IsOpen U) (f : I → E → ℂ) (v : I → ℝ)
    (hv : Summable v) (hv0 : ∀ i, 0 ≤ v i) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hbound : ∀ i x, x ∈ U → ‖f i x‖ ≤ v i) :
    AnalyticOnNhd ℂ (fun x => ∑' i : I, f i x) U ∧
      ∀ x ∈ U, ‖∑' i : I, f i x‖ ≤ ∑' i : I, v i := by
  let n : ℕ := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFunL
  let U' : Set (Fin n → ℂ) := e.symm ⁻¹' U
  let f' : I → (Fin n → ℂ) → ℂ := fun i y => f i (e.symm y)
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hf' : ∀ i, AnalyticOnNhd ℂ (f' i) U' := by
    intro i
    change AnalyticOnNhd ℂ (fun y => f i (e.symm y)) U'
    exact (hf i).compContinuousLinearMap (u := e.symm.toContinuousLinearMap)
  have hbound' : ∀ i y, y ∈ U' → ‖f' i y‖ ≤ v i := by
    intro i y hy
    exact hbound i (e.symm y) hy
  obtain ⟨hsum', hsum_bound'⟩ := hPi n U' hU' f' v hv hv0 hf' hbound'
  have hsum : AnalyticOnNhd ℂ (fun x => ∑' i : I, f i x) U := by
    have hsum_comp :
        AnalyticOnNhd ℂ (fun x => (fun y => ∑' i : I, f' i y) (e x))
          (e.toContinuousLinearMap ⁻¹' U') :=
      hsum'.compContinuousLinearMap (u := e.toContinuousLinearMap)
    have hset : e.toContinuousLinearMap ⁻¹' U' = U := by
      ext x
      simp [U']
    rw [hset] at hsum_comp
    have heq : (fun x => (fun y => ∑' i : I, f' i y) (e x)) =
        (fun x => ∑' i : I, f i x) := by
      funext x
      simp [f']
    simpa only [heq] using hsum_comp
  refine ⟨hsum, ?_⟩
  intro x hx
  have hx' : e x ∈ U' := by
    change e.symm (e x) ∈ U
    simpa using hx
  simpa [f'] using hsum_bound' (e x) hx'

end Hilbert16.MixedLayers
