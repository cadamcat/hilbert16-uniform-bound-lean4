import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.Flows.PeriodicExtension
import Hilbert16.Flows.RealAnalyticFlow
/-!
# Analytic return times

Transversality makes the scalar section equation invertible in the time variable. The analytic
implicit-function theorem then gives a local analytic return time and an analytic return
coordinate.
-/

noncomputable section

open Filter
open Set
open scoped Topology

universe u

namespace Hilbert16.Flows

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar continuous linear map is invertible when its value at `1` is nonzero. -/
theorem ContinuousLinearMap.isInvertible_of_apply_one_ne_zero
    {A : ℝ →L[ℝ] ℝ} (hA : A 1 ≠ 0) : A.IsInvertible := by
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := ℝ) A]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (A 1)⁻¹) ?_ ?_
  · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    ext
    simp [smul_eq_mul, hA]
  · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    ext
    simp [smul_eq_mul, hA]

end Hilbert16.Flows
