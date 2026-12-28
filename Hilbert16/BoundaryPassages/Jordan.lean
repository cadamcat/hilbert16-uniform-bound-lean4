import Schoenflies.JordanClosed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.BoundaryPassages.Crossings
import Hilbert16.Challenge
/-! # Jordan separation for simple periodic planar curves -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint
open scoped Topology

/-- The coordinate equivalence from the pair plane to the Euclidean plane. -/
def planeToEuclidean : Plane ≃L[ℝ] Schoenflies.Plane :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- Rescaling one simple period gives a Jordan loop on the unit interval. -/
theorem periodic_curve_isJordanCurve {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : Continuous z) (hperiodic : Function.Periodic z T)
    (hsimple : Set.InjOn z (Ico 0 T)) :
    Schoenflies.IsJordanCurve (planeToEuclidean '' range z) := by
  let f : ℝ → Schoenflies.Plane := fun t => planeToEuclidean (z (T * t))
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (planeToEuclidean.continuous.comp (hz.comp (continuous_const.mul continuous_id))).continuousOn
  · change planeToEuclidean (z (T * 0)) = planeToEuclidean (z (T * 1))
    simpa only [mul_zero, mul_one, zero_add] using congrArg planeToEuclidean (hperiodic 0).symm
  · intro s hs t ht heq
    have heq' := planeToEuclidean.injective heq
    have hst := hsimple
      (show T * s ∈ Ico 0 T from ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩)
      (show T * t ∈ Ico 0 T from ⟨mul_nonneg hT.le ht.1, by nlinarith [ht.2]⟩) heq'
    exact mul_left_cancel₀ hT.ne' hst
  · apply Set.Subset.antisymm
    · rintro w ⟨t, _, rfl⟩
      exact ⟨z (T * t), mem_range_self _, rfl⟩
    · rintro w ⟨_, ⟨s, rfl⟩, rfl⟩
      have hs : z s ∈ z '' Icc 0 T := by
        rw [← zero_add T, hperiodic.image_Icc hT 0]
        exact mem_range_self s
      obtain ⟨u, hu, hus⟩ := hs
      refine ⟨u / T, ⟨div_nonneg hu.1 hT.le, (div_le_one hT).mpr hu.2⟩, ?_⟩
      change planeToEuclidean (z (T * (u / T))) = planeToEuclidean (z s)
      rw [mul_div_cancel₀ _ hT.ne', hus]

/-- A simple periodic curve has the two complementary regions of the Jordan theorem. -/
theorem periodic_curve_isSeparating {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : Continuous z) (hperiodic : Function.Periodic z T)
    (hsimple : Set.InjOn z (Ico 0 T)) :
    Schoenflies.IsSeparating (planeToEuclidean '' range z) :=
  Schoenflies.jordan_curve_theorem (periodic_curve_isJordanCurve hT hz hperiodic hsimple)

/-- The bounded complementary component, expressed in pair coordinates. -/
def periodicInside (z : ℝ → Plane) : Set Plane :=
  planeToEuclidean ⁻¹' Schoenflies.inside (planeToEuclidean '' range z)

theorem periodicInside_isOpen {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : Continuous z) (hperiodic : Function.Periodic z T)
    (hsimple : Set.InjOn z (Ico 0 T)) : IsOpen (periodicInside z) :=
  (periodic_curve_isSeparating hT hz hperiodic hsimple).isOpen_inside.preimage
    planeToEuclidean.continuous

theorem periodicInside_frontier {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : Continuous z) (hperiodic : Function.Periodic z T)
    (hsimple : Set.InjOn z (Ico 0 T)) : frontier (periodicInside z) = range z := by
  have hsep := periodic_curve_isSeparating hT hz hperiodic hsimple
  change frontier (planeToEuclidean.toHomeomorph ⁻¹' _) = _
  rw [← planeToEuclidean.toHomeomorph.preimage_frontier, hsep.frontier_inside]
  exact planeToEuclidean.injective.preimage_image _

#print axioms periodic_curve_isJordanCurve
#print axioms periodic_curve_isSeparating
#print axioms periodicInside_frontier

end Hilbert16.BoundaryPassages
