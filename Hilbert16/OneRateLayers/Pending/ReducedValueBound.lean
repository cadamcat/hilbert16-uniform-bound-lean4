import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Uniform bound of the reduced endpoint output
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/- Proof sketch. Let `C₀ = {(1 : ℂ)} ×ˢ (Metric.closedBall (S.base.stateCenter : ℂ) (R.stateRadius / 2) ×ˢ Metric.closedBall (complexify S.base.parameterCenter) (2 * B.parameterRadius))`, compact (`isCompact_singleton.prod`, `ProperSpace` closed balls). It lies in `rectBox R` (time `1 ∈ Icc 0 1` at distance `0 < R.timeRadius`; `R.stateRadius / 2 < R.stateRadius`; `2 * B.parameterRadius < R.parameterRadius` by `B.parameter_room`). `R.flow` is continuous on `rectBox R` (`R.flow_analytic`), so `IsCompact.exists_bound_of_continuousOn` gives `M`. For `p, w` in the domains the argument of `R.flow` in `Y.value K J p w` lies in `C₀` by `Y.output_states` and `w ∈ layerBoundedBox` (`‖w.2.2.2 - complexify c‖ < 2 * B.parameterRadius`). `M` does not depend on `J`. -/
/-- The reduced endpoint output is bounded uniformly in the slow order: its state stays in a compact part of the endpoint room. Source: `07-regular.tex:398–416`. -/
theorem LayerReducedSystem.exists_value_bound (Y : LayerReducedSystem Φ) (K : ℕ) :
    ∃ M : ℝ, ∀ J p w, p ∈ reducedPolydisc (Y.radius K) (Y.dummy K) J →
      w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
      ‖Y.value K J p w‖ ≤ M := by
  classical
  let C : Set (OneRatePoint S.ordinaryDimension) :=
    ({(1 : ℂ)} : Set ℂ) ×ˢ
      (Metric.closedBall (S.base.stateCenter : ℂ) (R.stateRadius / 2) ×ˢ
        Metric.closedBall (complexify S.base.parameterCenter) (2 * B.parameterRadius))
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_singleton.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hparamRoom : 16 * B.parameterRadius < R.parameterRadius := by
    calc
      16 * B.parameterRadius < min S.base.parameterRadius
          (min R.parameterRadius N.parameterRadius) := B.parameter_room
      _ ≤ min R.parameterRadius N.parameterRadius := min_le_right _ _
      _ ≤ R.parameterRadius := min_le_left _ _
  have hCsubset : C ⊆ rectBox R := by
    intro x hx
    change x.1 ∈ ({(1 : ℂ)} : Set ℂ) ∧
      x.2.1 ∈ Metric.closedBall (S.base.stateCenter : ℂ) (R.stateRadius / 2) ∧
      x.2.2 ∈ Metric.closedBall (complexify S.base.parameterCenter) (2 * B.parameterRadius) at hx
    rcases hx with ⟨ht, hs, hη⟩
    have ht : x.1 = (1 : ℂ) := Set.mem_singleton_iff.mp ht
    have hs : ‖x.2.1 - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hη : ‖x.2.2 - complexify S.base.parameterCenter‖ ≤ 2 * B.parameterRadius := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hη
    change (∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < R.timeRadius) ∧
      ‖x.2.1 - (S.base.stateCenter : ℂ)‖ < R.stateRadius ∧
      ‖x.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius
    refine ⟨⟨1, by norm_num, ?_⟩, ?_, ?_⟩
    · simpa [ht] using R.time_positive
    · calc
        ‖x.2.1 - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 := hs
        _ < R.stateRadius := by nlinarith [R.state_positive]
    · calc
        ‖x.2.2 - complexify S.base.parameterCenter‖ ≤ 2 * B.parameterRadius := hη
        _ < R.parameterRadius := by nlinarith [B.parameter_positive, hparamRoom]
  have hcont : ContinuousOn R.flow (rectBox R) := R.flow_analytic.continuousOn
  obtain ⟨M, hM⟩ := hCcompact.exists_bound_of_continuousOn (hcont.mono hCsubset)
  refine ⟨M, fun J p w hp hw => ?_⟩
  have hstate := Y.output_states K J p w hp hw
  rcases hw with ⟨_, _, _, hparam⟩
  have harg :
      ((1 : ℂ), Y.path K J p w 1 +
        chargeTransform N K J ((1 : ℂ), Y.path K J p w 1, w.2.2.2)
          (layerEndpointLeft S w p.1) p.2.2, w.2.2.2) ∈ C := by
    change (1 : ℂ) ∈ ({(1 : ℂ)} : Set ℂ) ∧
      (Y.path K J p w 1 +
        chargeTransform N K J ((1 : ℂ), Y.path K J p w 1, w.2.2.2)
          (layerEndpointLeft S w p.1) p.2.2) ∈
        Metric.closedBall (S.base.stateCenter : ℂ) (R.stateRadius / 2) ∧
      w.2.2.2 ∈ Metric.closedBall (complexify S.base.parameterCenter)
        (2 * B.parameterRadius)
    refine ⟨Set.mem_singleton_iff.mpr rfl, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact hstate
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact hparam.le
  change ‖R.flow ((1 : ℂ), Y.path K J p w 1 +
      chargeTransform N K J ((1 : ℂ), Y.path K J p w 1, w.2.2.2)
        (layerEndpointLeft S w p.1) p.2.2, w.2.2.2)‖ ≤ M
  exact hM _ harg

end Hilbert16.OneRateLayers
