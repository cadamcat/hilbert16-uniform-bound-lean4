import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.Set.Card
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.RegularLevelChart
/-!
# Discrete fibers of regular square systems

Every zero of a regular square equation map is isolated. Consequently its
parameter fibers are discrete, their connected components are singletons,
and the component count equals the point count, including infinite fibers.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set
open scoped ContDiff

/-- A zero with bijective derivative is isolated in the restricted zero locus. -/
theorem isIsolated_regular_zero {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (F : Space d → Space d) (hF : ContDiffOn ℝ ∞ F U)
    (x : Space d) (hx : x ∈ U) (hzero : F x = 0)
    (hreg : Function.Bijective (fderiv ℝ F x)) :
    IsIsolated {y | y ∈ U ∧ F y = 0} x := by
  obtain ⟨e, hxe, _, hef, _⟩ := exists_smooth_local_equiv_at hU F hF x hx hreg
  refine ⟨⟨hx, hzero⟩, e.source, e.open_source, hxe, ?_⟩
  intro y hy hySource
  exact e.injOn hySource hxe (by rw [hef, hy.2, hzero])

/-- The ambient-neighborhood isolation predicate makes the whole set discrete
when it holds at every point. -/
theorem isDiscrete_of_forall_isIsolated {d : ℕ} {s : Set (Space d)}
    (h : ∀ x ∈ s, IsIsolated s x) : IsDiscrete s := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨_, W, hW, hxW, huniq⟩ := h x hx
  refine ⟨W, hW, ?_⟩
  ext y
  constructor
  · intro hy
    exact mem_singleton_iff.mpr (huniq y hy.2 hy.1)
  · intro hy
    have hyx := mem_singleton_iff.mp hy
    subst y
    exact ⟨hxW, hx⟩

/-- Every component of a discrete set containing a given point is its singleton. -/
theorem connectedComponentIn_eq_singleton_of_isDiscrete {d : ℕ}
    {s : Set (Space d)} (hs : IsDiscrete s) {x : Space d} (hx : x ∈ s) :
    connectedComponentIn s x = {x} := by
  ext y
  constructor
  · intro hy
    exact mem_singleton_iff.mpr
      (isPreconnected_connectedComponentIn.constant_of_mapsTo hs continuous_id.continuousOn
        (connectedComponentIn_subset s x) hy (mem_connectedComponentIn hx))
  · intro hy
    have hyx := mem_singleton_iff.mp hy
    subst y
    exact mem_connectedComponentIn hx

theorem components_eq_singletons_of_isDiscrete {d : ℕ}
    {s : Set (Space d)} (hs : IsDiscrete s) :
    components s = (fun x => ({x} : Set (Space d))) '' s := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (connectedComponentIn_eq_singleton_of_isDiscrete hs hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (connectedComponentIn_eq_singleton_of_isDiscrete hs hx).symm⟩

theorem components_encard_eq_of_isDiscrete {d : ℕ}
    {s : Set (Space d)} (hs : IsDiscrete s) : (components s).encard = s.encard := by
  rw [components_eq_singletons_of_isDiscrete hs]
  apply Function.Injective.encard_image
  intro x y hxy
  change ({x} : Set (Space d)) = {y} at hxy
  have hx : x ∈ ({y} : Set (Space d)) := by
    rw [← hxy]
    exact mem_singleton x
  exact mem_singleton_iff.mp hx

/-- Row regularity of a square system isolates every point in every fiber. -/
theorem square_fiber_isIsolated {a n : ℕ} (S : OpenSystem a n n) (hreg : S.RowRegular)
    (p : Space a) (x : Space n) (hx : x ∈ S.fiber p) : IsIsolated (S.fiber p) x := by
  let U : Set (Space n) := (fun y => Fin.append p y) ⁻¹' S.domain
  have hi : ContDiff ℝ ∞ (fun y : Space n => Fin.append p y) :=
    (appendCoordinates a n).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hU : IsOpen U := S.domain_open.preimage hi.continuous
  have hF : ContDiffOn ℝ ∞ (fun y => S.equation (Fin.append p y)) U :=
    S.equation_analytic.contDiffOn_of_completeSpace.comp hi.contDiffOn (fun _ hy => hy)
  have hsurj := hreg.2 p x hx
  exact isIsolated_regular_zero hU _ hF x hx.1 hx.2
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

theorem square_fiber_isDiscrete {a n : ℕ} (S : OpenSystem a n n) (hreg : S.RowRegular)
    (p : Space a) : IsDiscrete (S.fiber p) :=
  isDiscrete_of_forall_isIsolated (square_fiber_isIsolated S hreg p)

theorem square_fiber_component_eq_singleton {a n : ℕ} (S : OpenSystem a n n)
    (hreg : S.RowRegular) (p : Space a) {x : Space n} (hx : x ∈ S.fiber p) :
    connectedComponentIn (S.fiber p) x = {x} :=
  connectedComponentIn_eq_singleton_of_isDiscrete (square_fiber_isDiscrete S hreg p) hx

theorem square_fiber_components_encard {a n : ℕ} (S : OpenSystem a n n)
    (hreg : S.RowRegular) (p : Space a) :
    (components (S.fiber p)).encard = (S.fiber p).encard :=
  components_encard_eq_of_isDiscrete (square_fiber_isDiscrete S hreg p)

/-- In the square case the uniform component bound is exactly a uniform bound
on the number of points in each fiber. -/
theorem square_uniformComponentBound_iff {a n : ℕ} (S : OpenSystem a n n)
    (hreg : S.RowRegular) :
    S.UniformComponentBound ↔ ∃ N : ℕ, ∀ p : Space a, (S.fiber p).encard ≤ N := by
  simp only [UniformComponentBound, square_fiber_components_encard S hreg]

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.isIsolated_regular_zero
#print axioms Hilbert16.ProjectionCount.components_encard_eq_of_isDiscrete
#print axioms Hilbert16.ProjectionCount.square_fiber_isIsolated
#print axioms Hilbert16.ProjectionCount.square_fiber_components_encard
#print axioms Hilbert16.ProjectionCount.square_uniformComponentBound_iff
