import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The rectified flow is bounded at time one on closed state and parameter balls
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec}

/- Proof sketch. The set `K := {(1 : ℂ)} ×ˢ Metric.closedBall (S.base.stateCenter : ℂ) ρ ×ˢ Metric.closedBall (complexify S.base.parameterCenter) π` is compact (`isCompact_singleton.prod`, `isCompact_closedBall`, proper finite-dimensional spaces) and lies in `rectBox R` (time: `t = 1 ∈ Icc 0 1`, `‖1 - 1‖ = 0 < R.time_positive`; state and parameter: strict inequalities `hρ`, `hπ`). `R.flow_analytic` gives `ContinuousOn R.flow (rectBox R)` (`AnalyticOnNhd.continuousOn`), hence on `K`; take `M` from `IsCompact.exists_bound_of_continuousOn`. -/
/-- At time one the rectified flow is bounded on closed state and parameter balls inside its box. -/
theorem exists_flow_bound_at_one (R : LayerRectification S) {ρ π : ℝ} (hρ : ρ < R.stateRadius)
    (hπ : π < R.parameterRadius) :
    ∃ M : ℝ, ∀ (y : ℂ) (η : ComplexSpace S.ordinaryDimension),
      ‖y - (S.base.stateCenter : ℂ)‖ ≤ ρ → ‖η - complexify S.base.parameterCenter‖ ≤ π →
        ‖R.flow ((1 : ℂ), y, η)‖ ≤ M := by
  set K : Set (OneRatePoint S.ordinaryDimension) :=
    {1} ×ˢ Metric.closedBall (S.base.stateCenter : ℂ) ρ ×ˢ
      Metric.closedBall (complexify S.base.parameterCenter : ComplexSpace S.ordinaryDimension) π
    with hKdef
  have hK : IsCompact K :=
    isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hsub : K ⊆ rectBox R := by
    rintro ⟨t, z, η⟩ ⟨rfl, hz, hη⟩
    simp only [Metric.mem_closedBall, dist_eq_norm] at hz hη
    exact ⟨⟨1, right_mem_Icc.2 zero_le_one, by simpa using R.time_positive⟩,
      lt_of_le_of_lt hz hρ, lt_of_le_of_lt hη hπ⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (R.flow_analytic.continuousOn.mono hsub)
  refine ⟨M, fun y η hy hη => hM _ ?_⟩
  simp only [hKdef, Set.mem_prod, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
  exact ⟨trivial, hy, hη⟩

end Hilbert16.OneRateLayers
