import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.CountableCharts
import Hilbert16.ProjectionCount.CriticalValues
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Critical values through countable parametrizations

Critical-value nullity in equal-dimensional coordinate spaces extends to a
countable cover by local parametrizations. No measurability of the critical
subset or its image is required.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open MeasureTheory
open Hilbert16.Blueprint

/-- A map has null image on a subset covered by countably many parametrizations
when all corresponding coordinate maps have singular derivatives there. -/
theorem image_null_of_countable_critical_parametrizations
    {X ι : Type*} [Countable ι] {k : ℕ}
    (P : X → Space k) (s : Set X) (V : ι → Set (Space k))
    (ψ : ι → Space k → X) (hcover : s ⊆ ⋃ i, ψ i '' V i)
    (hdiff : ∀ i q, q ∈ V i → DifferentiableAt ℝ (P ∘ ψ i) q)
    (hsing : ∀ i q, q ∈ V i → ψ i q ∈ s →
      ¬ Function.Surjective (fderiv ℝ (P ∘ ψ i) q)) :
    volume (P '' s) = 0 := by
  let critical : ι → Set (Space k) := fun i => {q | q ∈ V i ∧ ψ i q ∈ s}
  have hnull : ∀ i, volume ((P ∘ ψ i) '' critical i) = 0 := by
    intro i
    apply critical_values_null
    · intro q hq
      exact hdiff i q hq.1
    · intro q hq
      exact hsing i q hq.1 hq.2
  have hsub : P '' s ⊆ ⋃ i, (P ∘ ψ i) '' critical i := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hz)
    obtain ⟨q, hq, hψq⟩ := hi
    refine Set.mem_iUnion.mpr ⟨i, q, ⟨hq, ?_⟩, ?_⟩
    · rwa [hψq]
    · change P (ψ i q) = P z
      rw [hψq]
  exact measure_mono_null hsub (measure_iUnion_null hnull)

/-- On a regular square zero locus, a smooth map has null image on any subset
where its expression in every local zero-level chart has singular derivative. -/
theorem zero_level_critical_values_null {r n : ℕ} {U : Set (Space (r + n))}
    (hU : IsOpen U) (F : Space (r + n) → Space n)
    (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ (q : Space r) (x : Space n), Fin.append q x ∈ U →
      F (Fin.append q x) = 0 →
      Function.Surjective (fderiv ℝ (fun y => F (Fin.append q y)) x))
    (P : Space (r + n) → Space r) (hP : ContDiffOn ℝ ∞ P U)
    (s : Set (Space (r + n))) (hs : ∀ z ∈ s, z ∈ U ∧ F z = 0)
    (hcritical : ∀ C : ZeroLevelChart F U, ∀ q ∈ C.base,
      C.parametrize q ∈ s →
      ¬ Function.Surjective (fderiv ℝ (P ∘ C.parametrize) q)) :
    volume (P '' s) = 0 := by
  obtain ⟨ι, hcount, C, hcover⟩ := exists_countable_zero_level_charts hU F hF hreg
  letI : Countable ι := hcount
  apply image_null_of_countable_critical_parametrizations P s
    (fun i => (C i).base) (fun i => (C i).parametrize)
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z (hs z hz).1 (hs z hz).2
    obtain ⟨hq, hψq⟩ := (C i).cover_source z hi (hs z hz).2
    exact Set.mem_iUnion.mpr ⟨i, parameterCoordinates z, hq, hψq⟩
  · intro i q hq
    have hqU : (C i).parametrize q ∈ U :=
      (C i).source_subset ((C i).map_base q hq).1
    have hPAt : ContDiffAt ℝ ∞ P ((C i).parametrize q) :=
      hP.contDiffAt (hU.mem_nhds hqU)
    have hψAt : ContDiffAt ℝ ∞ (C i).parametrize q :=
      (C i).smooth.contDiffAt ((C i).base_open.mem_nhds hq)
    exact (hPAt.comp q hψAt).differentiableAt (by simp)
  · intro i q hq hqs
    exact hcritical (C i) q hq hqs

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.image_null_of_countable_critical_parametrizations
#print axioms Hilbert16.ProjectionCount.zero_level_critical_values_null
