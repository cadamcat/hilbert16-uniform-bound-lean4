import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.BoundaryPassages.ChartSides
import Hilbert16.BoundaryPassages.Jordan
import Hilbert16.BoundaryPassages.LocalStraightening
import Hilbert16.BoundaryPassages.OrientedSides
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.BoundaryPassages.PeriodicIsolation
import Hilbert16.Challenge
/-! # Positive local defining functions for regular periodic curves -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A positive local defining function with a specified tangent orientation. -/
def PositiveLocalDefiningFunction (z : ℝ → Plane) (s : ℝ) (forward : Bool) : Prop :=
  ∃ ρ : Plane → ℝ, ContDiffAt ℝ 1 ρ (z s) ∧
    HasFDerivAt ρ (clockSign forward • determinantFunctional (deriv z s)) (z s) ∧
    ρ (z s) = 0 ∧
    (∀ᶠ w in 𝓝 (z s), w ∈ periodicInside z ↔ 0 < ρ w) ∧
    ∀ᶠ u in 𝓝 s, ρ (z u) = 0

/-- A normal chart can be shrunk until its axis is precisely the full periodic image. -/
theorem periodic_straightening_chart {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : ContDiff ℝ 1 z) (hp : Function.Periodic z T) (hi : Set.InjOn z (Ico 0 T))
    (s : ℝ) (hv : deriv z s ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (r : ℝ), 0 < r ∧
      (e : Plane → Plane) = curveNormalMap z (deriv z s) ∧
      chartRectangle s r ⊆ e.source ∧ e (s, 0) = z s ∧ e.symm (z s) = (s, 0) ∧
      (∀ p ∈ chartRectangle s r, e p ∈ range z ↔ p.2 = 0) ∧
      ContDiffAt ℝ 1 (e.symm : Plane → Plane) (z s) ∧
      HasFDerivAt (fun w => tangentSquare (deriv z s) * (e.symm w).2)
        (determinantFunctional (deriv z s)) (z s) := by
  obtain ⟨e, he, hsource, htarget, hinv, hcd, hd⟩ := regular_curve_local_straightening hz s hv
  have hbase : e (s, 0) = z s := by simp [he, curveNormalMap]
  let J : Set ℝ := (fun t => (t, (0 : ℝ))) ⁻¹' e.source
  have hJopen : IsOpen J := e.open_source.preimage (continuous_id.prodMk continuous_const)
  have hsJ : s ∈ J := hsource
  have hisolate := periodic_local_image hT hz.continuous hp hi s hJopen hsJ
  have hnear : ∀ᶠ p in 𝓝 (s, (0 : ℝ)),
      p ∈ e.source ∧ (e p ∈ range z → (e.symm (e p)).2 = 0) := by
    have hc : ContinuousAt e (s, (0 : ℝ)) := e.continuousAt hsource
    rw [← hbase] at hisolate
    filter_upwards [e.open_source.mem_nhds hsource, hc.eventually hisolate] with p hps hiso
    refine ⟨hps, ?_⟩
    intro hpr
    obtain ⟨u, hu, hue⟩ := hiso hpr
    have hmap : e (u, 0) = e p := by simpa [he, curveNormalMap] using hue
    rw [← hmap, e.left_inv hu]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hRball : chartRectangle s r ⊆ Metric.ball (s, (0 : ℝ)) r := by
    intro p hpR
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    constructor
    · constructor <;> linarith [hpR.1.1, hpR.1.2]
    · constructor <;> linarith [hpR.2.1, hpR.2.2]
  have hRsource : chartRectangle s r ⊆ e.source := fun p hpr => (hball p (hRball hpr)).1
  refine ⟨e, r, hr, he, hRsource, hbase, hinv, ?_, hcd, hd⟩
  intro p hpr
  constructor
  · intro hpc
    simpa only [e.left_inv (hRsource hpr)] using (hball p (hRball hpr)).2 hpc
  · intro hpzero
    have hep : e p = z p.1 := by simp [he, curveNormalMap, hpzero]
    rw [hep]
    exact mem_range_self _

/-- The unbounded complementary region in pair coordinates. -/
def periodicOutside (z : ℝ → Plane) : Set Plane :=
  planeToEuclidean ⁻¹' Schoenflies.outside (planeToEuclidean '' range z)

theorem periodic_regions_cover (z : ℝ → Plane) :
    periodicInside z ∪ periodicOutside z = (range z)ᶜ := by
  change _ ⁻¹' _ ∪ _ ⁻¹' _ = _
  rw [← preimage_union, Schoenflies.inside_union_outside, preimage_compl,
    planeToEuclidean.injective.preimage_image]

theorem periodic_regions_disjoint (z : ℝ → Plane) :
    Disjoint (periodicInside z) (periodicOutside z) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hx hy

/-- Every point of a simple regular periodic curve has a signed positive defining
function. The orientation is allowed to depend on the point here. -/
theorem regular_periodic_local_defining_function {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : ContDiff ℝ 1 z) (hp : Function.Periodic z T) (hi : Set.InjOn z (Ico 0 T))
    (s : ℝ) (hv : deriv z s ≠ 0) :
    ∃ forward : Bool, PositiveLocalDefiningFunction z s forward := by
  obtain ⟨e, r, hr, he, hsource, hbase, hinv, haxis, hcd, hd⟩ :=
    periodic_straightening_chart hT hz hp hi s hv
  have hsep := periodic_curve_isSeparating hT hz.continuous hp hi
  have hU : IsOpen (periodicInside z) := periodicInside_isOpen hT hz.continuous hp hi
  have hV : IsOpen (periodicOutside z) := hsep.isOpen_outside.preimage planeToEuclidean.continuous
  have hfU : e (s, 0) ∈ frontier (periodicInside z) := by
    rw [periodicInside_frontier hT hz.continuous hp hi, hbase]
    exact mem_range_self _
  have hfV : e (s, 0) ∈ frontier (periodicOutside z) := by
    change e (s, 0) ∈ frontier (planeToEuclidean.toHomeomorph ⁻¹' _)
    rw [← planeToEuclidean.toHomeomorph.preimage_frontier, hsep.frontier_outside]
    change planeToEuclidean (e (s, 0)) ∈ planeToEuclidean '' range z
    exact ⟨z s, mem_range_self _, congrArg planeToEuclidean hbase.symm⟩
  have hsides := separating_chart_sides hU hV (periodic_regions_disjoint z)
    (periodic_regions_cover z) e hr hsource haxis hfU hfV
  let ρ : Plane → ℝ := fun w => tangentSquare (deriv z s) * (e.symm w).2
  have hρcd : ContDiffAt ℝ 1 ρ (z s) := contDiffAt_const.mul hcd.snd
  have hρzero : ρ (z s) = 0 := by simp [ρ, hinv]
  have hWopen := e.isOpen_image_of_subset_source (chartRectangle_isOpen s r) hsource
  have hWmem : z s ∈ e '' chartRectangle s r := ⟨(s, 0), chartRectangle_mem hr, hbase⟩
  have hzero : ∀ᶠ u in 𝓝 s, ρ (z u) = 0 := by
    filter_upwards [hz.continuous.continuousAt.eventually (hWopen.mem_nhds hWmem)] with u hu
    obtain ⟨p, hpR, hpu⟩ := hu
    have hpzero := (haxis p hpR).mp (hpu ▸ mem_range_self u)
    simp only [ρ, ← hpu, e.left_inv (hsource hpR), hpzero, mul_zero]
  rcases hsides with hpos | hneg
  · refine ⟨true, ρ, hρcd, ?_, hρzero, ?_, hzero⟩
    · simpa [clockSign, ρ] using hd
    · filter_upwards [hWopen.mem_nhds hWmem] with w hw
      obtain ⟨p, hpR, rfl⟩ := hw
      simpa only [ρ, e.left_inv (hsource hpR),
        mul_pos_iff_of_pos_left (tangentSquare_pos hv)] using hpos p hpR
  · refine ⟨false, -ρ, hρcd.neg, ?_, ?_, ?_, ?_⟩
    · have hneg : clockSign false • determinantFunctional (deriv z s) =
          -determinantFunctional (deriv z s) := by
        apply ContinuousLinearMap.ext
        intro w
        simp [clockSign]
      rw [hneg]
      exact hd.neg
    · simpa only [Pi.neg_apply, hρzero, neg_zero]
    · filter_upwards [hWopen.mem_nhds hWmem] with w hw
      obtain ⟨p, hpR, rfl⟩ := hw
      simpa [Pi.neg_apply, neg_pos, ρ, e.left_inv (hsource hpR),
        mul_neg_iff, tangentSquare_pos hv, not_lt_of_ge (tangentSquare_pos hv).le]
        using hneg p hpR
    · filter_upwards [hzero] with u hu
      simp only [Pi.neg_apply, hu, neg_zero]

#print axioms periodic_straightening_chart
#print axioms regular_periodic_local_defining_function

end Hilbert16.BoundaryPassages
