import Mathlib.Topology.Compactness.Lindelof
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.RegularLevelChart
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Countable charts for regular equation levels

The zero locus of a smooth square equation system with regular unknown block
is covered by countably many smooth local graphs retaining the original domain.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

/-- A smooth parametrization of all zeros in an ambient open neighborhood,
with projection to the parameter coordinates as its inverse. -/
structure ZeroLevelChart {r n : ℕ} (F : Space (r + n) → Space n)
    (U : Set (Space (r + n))) where
  source : Set (Space (r + n))
  base : Set (Space r)
  parametrize : Space r → Space (r + n)
  source_open : IsOpen source
  source_subset : source ⊆ U
  base_open : IsOpen base
  smooth : ContDiffOn ℝ ∞ parametrize base
  map_base : ∀ q ∈ base,
    parametrize q ∈ source ∧ parameterCoordinates (parametrize q) = q ∧
      F (parametrize q) = 0
  cover_source : ∀ z ∈ source, F z = 0 →
    parameterCoordinates z ∈ base ∧ parametrize (parameterCoordinates z) = z

/-- A regular square zero locus has a countable cover by smooth local graphs.
The index type is allowed to be empty when the zero locus is empty. -/
theorem exists_countable_zero_level_charts {r n : ℕ} {U : Set (Space (r + n))}
    (hU : IsOpen U) (F : Space (r + n) → Space n)
    (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ (q : Space r) (x : Space n), Fin.append q x ∈ U →
      F (Fin.append q x) = 0 →
      Function.Surjective (fderiv ℝ (fun y => F (Fin.append q y)) x)) :
    ∃ (ι : Type) (_ : Countable ι) (C : ι → ZeroLevelChart F U),
      ∀ z ∈ U, F z = 0 → ∃ i, z ∈ (C i).source := by
  classical
  let Z : Set (Space (r + n)) := {z | z ∈ U ∧ F z = 0}
  have hcharts : ∀ z : Z, ∃ C : ZeroLevelChart F U, (z : Space (r + n)) ∈ C.source := by
    intro z
    let q : Space r := parameterCoordinates (z : Space (r + n))
    let x : Space n := fun i => (z : Space (r + n)) (Fin.natAdd r i)
    have hsplit : Fin.append q x = (z : Space (r + n)) :=
      Fin.append_castAdd_natAdd
    have hroot : Fin.append q x ∈ U := by
      simpa only [hsplit] using z.2.1
    have hzero : F (Fin.append q x) = 0 := by
      simpa only [hsplit] using z.2.2
    have hsurj := hreg q x hroot hzero
    have hbij : Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x) :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    obtain ⟨W, V, ψ, hW, hzW, hWU, hV, _, hψ, _, hmap, hcover⟩ :=
      exists_regular_zero_level_chart hU F hF q x hroot hzero hbij
    refine ⟨{
      source := W
      base := V
      parametrize := ψ
      source_open := hW
      source_subset := hWU
      base_open := hV
      smooth := hψ
      map_base := hmap
      cover_source := hcover }, ?_⟩
    simpa only [hsplit] using hzW
  choose C hC using hcharts
  have hcover : Z ⊆ ⋃ z : Z, (C z).source := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hC ⟨z, hz⟩⟩
  obtain ⟨c, hcount, hsubcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof Z).elim_countable_subcover
      (fun z : Z => (C z).source) (fun z => (C z).source_open) hcover
  refine ⟨c, hcount.to_subtype, (fun i => C i.1), ?_⟩
  intro z hz hzF
  have hzZ : z ∈ Z := ⟨hz, hzF⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsubcover hzZ)
  obtain ⟨hic, hzi⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i, hic⟩, hzi⟩

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.exists_countable_zero_level_charts
