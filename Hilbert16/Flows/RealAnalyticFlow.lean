import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Flows.Basic
import OAI.Geometry.SplitTangent.TensorVanishing
/-!
# Real analytic local flows

The complex local flow of a real polynomial vector field restricts to its real flow by ODE
uniqueness. Its real-coordinate projection is analytic in time and initial state.
-/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace Hilbert16.Flows

/-- Two local solutions of a continuously differentiable polynomial field that agree initially
agree throughout a closed time interval. -/
theorem PolynomialVectorField.eqOn_of_hasDerivAt_Icc
    (V : PolynomialVectorField) (hV : ContDiff ℝ 1 V.toFun)
    {a b : ℝ} {γ δ : ℝ → Plane}
    (hγcontinuous : ContinuousOn γ (Icc a b))
    (hγderiv : ∀ t ∈ Ico a b, HasDerivAt γ (V.toFun (γ t)) t)
    (hδcontinuous : ContinuousOn δ (Icc a b))
    (hδderiv : ∀ t ∈ Ico a b, HasDerivAt δ (V.toFun (δ t)) t)
    (hstart : γ a = δ a) : EqOn γ δ (Icc a b) := by
  have hγcompact : IsCompact (γ '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hγcontinuous
  have hδcompact : IsCompact (δ '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hδcontinuous
  obtain ⟨R, hR⟩ := hγcompact.union hδcompact |>.isBounded.subset_closedBall (0 : Plane)
  let S : Set Plane := closedBall (0 : Plane) R
  have hSconvex : Convex ℝ S := convex_closedBall _ _
  have hScompact : IsCompact S := by simpa [S] using isCompact_closedBall (0 : Plane) R
  obtain ⟨K, hLip⟩ := hV.contDiffOn.exists_lipschitzOnWith (by norm_num) hSconvex hScompact
  have hγmem (t : ℝ) (ht : t ∈ Ico a b) : γ t ∈ S :=
    hR (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  have hδmem (t : ℝ) (ht : t ∈ Ico a b) : δ t ∈ S :=
    hR (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ : ℝ => V.toFun) (s := fun _ : ℝ => S) (K := K)
    (fun _ _ => hLip) hγcontinuous
    (fun t ht => (hγderiv t ht).hasDerivWithinAt) hγmem hδcontinuous
    (fun t ht => (hδderiv t ht).hasDerivWithinAt) hδmem hstart

namespace AnalyticFlowSegment

end AnalyticFlowSegment

namespace AnalyticFlowChain

end AnalyticFlowChain

end Hilbert16.Flows
