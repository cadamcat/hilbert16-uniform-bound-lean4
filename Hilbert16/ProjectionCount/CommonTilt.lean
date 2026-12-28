import Mathlib.MeasureTheory.Measure.Haar.Unique
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.FubiniSelection
import Hilbert16.ProjectionCount.RetainedProjection
/-!
# Common regular tilts

Nullity of the bad parameter and tilt values, together with Fubini's theorem,
gives a fixed tilt whose square equation systems are regular for almost every
remaining parameter.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint MeasureTheory

/-- A null measurable set of concatenated coordinates has a product-null
preimage under the coordinate concatenation map. -/
theorem append_preimage_prod_null {b k : ℕ} (s : Set (Space (b + k)))
    (hs : MeasurableSet s) (hnull : volume s = 0) :
    ((volume : Measure (Space b)).prod (volume : Measure (Space k)))
      ((appendCoordinates b k) ⁻¹' s) = 0 := by
  let μ : Measure (Space b × Space k) :=
    (volume : Measure (Space b)).prod (volume : Measure (Space k))
  let : (volume : Measure (Space b)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_pi (Fin b)
  let : (volume : Measure (Space k)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : μ.IsAddHaarMeasure := by
    dsimp [μ]
    infer_instance
  let : SigmaFinite (μ.map (appendCoordinates b k)) :=
    (appendCoordinates b k).toHomeomorph.isClosedEmbedding.measurableEmbedding.sigmaFinite_map
  let : (μ.map (appendCoordinates b k)).IsAddHaarMeasure :=
    (appendCoordinates b k).isAddHaarMeasure_map μ
  have hac : μ.map (appendCoordinates b k) ≪ (volume : Measure (Space (b + k))) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hzero : μ.map (appendCoordinates b k) s = 0 := hac hnull
  rwa [Measure.map_apply (appendCoordinates b k).continuous.measurable hs] at hzero

/-- Almost every tilt gives regular square systems for almost every retained
parameter, simultaneously at all solutions of the specified open system. -/
theorem ae_common_regular_tilts {b k n : ℕ}
    {U : Set (Space b × Space (k + n))} (hU : IsOpen U)
    (F : Space b × Space (k + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ (b₀ : Space b) (t : Space k) (x : Space n),
      (b₀, Fin.append t x) ∈ U → F (b₀, Fin.append t x) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F (b₀, Fin.append t v)) x))
    (L : Space b × Space (k + n) → Space k) (hL : ContDiffOn ℝ ∞ L U) :
    ∀ᵐ ell : Space k ∂volume, ∀ᵐ b₀ : Space b ∂volume,
      ∀ y : Space (k + n), (b₀, y) ∈ U → F (b₀, y) = 0 → L (b₀, y) = ell →
        Function.Bijective (fderiv ℝ (fun v => (F (b₀, v), L (b₀, v))) y) := by
  classical
  let bad : Set (Space b × Space (k + n)) :=
    {z | z ∈ U ∧ F z = 0 ∧ ¬ Function.Bijective
      (fderiv ℝ (fun v => (F (z.1, v), L (z.1, v))) z.2)}
  have hnull : volume ((fun z => Fin.append z.1 (L z)) '' bad) = 0 :=
    retained_projection_bad_values_null hU F hF hreg L hL bad
      (fun z hz => ⟨hz.1, hz.2.1⟩) (fun z hz => hz.2.2)
  obtain ⟨B, hsub, hBmeas, hBnull⟩ := exists_measurable_superset_of_null hnull
  let badProd : Set (Space b × Space k) := (appendCoordinates b k) ⁻¹' B
  have hmeas : MeasurableSet badProd :=
    hBmeas.preimage (appendCoordinates b k).continuous.measurable
  have hprodnull : ((volume : Measure (Space b)).prod (volume : Measure (Space k)))
      badProd = 0 := append_preimage_prod_null B hBmeas hBnull
  have hae := ae_sections_of_prod_null badProd hmeas hprodnull
  filter_upwards [hae] with ell hell
  filter_upwards [hell] with b₀ hb
  intro y hy hFy hLy
  by_contra hsing
  apply hb
  change appendCoordinates b k (b₀, ell) ∈ B
  apply hsub
  refine ⟨(b₀, y), ⟨hy, hFy, hsing⟩, ?_⟩
  change Fin.append b₀ (L (b₀, y)) = Fin.append b₀ ell
  rw [hLy]

/-- One tilt works simultaneously at all solutions for almost every retained
parameter. -/
theorem exists_common_regular_tilt {b k n : ℕ}
    {U : Set (Space b × Space (k + n))} (hU : IsOpen U)
    (F : Space b × Space (k + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ (b₀ : Space b) (t : Space k) (x : Space n),
      (b₀, Fin.append t x) ∈ U → F (b₀, Fin.append t x) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F (b₀, Fin.append t v)) x))
    (L : Space b × Space (k + n) → Space k) (hL : ContDiffOn ℝ ∞ L U) :
    ∃ ell : Space k, ∀ᵐ b₀ : Space b ∂volume,
      ∀ y : Space (k + n), (b₀, y) ∈ U → F (b₀, y) = 0 → L (b₀, y) = ell →
        Function.Bijective (fderiv ℝ (fun v => (F (b₀, v), L (b₀, v))) y) :=
  (ae_common_regular_tilts hU F hF hreg L hL).exists

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.append_preimage_prod_null
#print axioms Hilbert16.ProjectionCount.ae_common_regular_tilts
#print axioms Hilbert16.ProjectionCount.exists_common_regular_tilt
