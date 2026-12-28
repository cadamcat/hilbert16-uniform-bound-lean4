import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Lipschitz bound of the endpoint base-flow operation
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The compact set `{1} ×ˢ closedBall c_s (3/4 R.stateRadius) ×ˢ closedBall c_p (R.parameterRadius / 2)` lies in `rectBox R`; `R.flow` is continuous there (`R.flow_analytic`), bounded by `M` (`IsCompact.exists_bound_of_continuousOn`). For `‖y - c_s‖ ≤ R.stateRadius / 2` the disk of radius `R.stateRadius / 4` about `y` lies in that set, so Cauchy's estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `‖deriv (fun z => R.flow (1, z, η)) y‖ ≤ 4 * M / R.stateRadius`. The closed ball is convex: `Convex.norm_image_sub_le_of_norm_deriv_le` with `L = 4 * max M 0 / R.stateRadius`. -/
/-- The endpoint base-flow operation is Lipschitz in the state on the closed half state disk, uniformly for parameters in the closed half parameter disk. -/
theorem rectFlow_lipschitz {S : LayerSpec} (R : LayerRectification S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ η : ComplexSpace S.ordinaryDimension,
      ‖η - complexify S.base.parameterCenter‖ ≤ R.parameterRadius / 2 →
      ∀ y y' : ℂ, ‖y - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 →
        ‖y' - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 →
        ‖R.flow ((1 : ℂ), y, η) - R.flow ((1 : ℂ), y', η)‖ ≤ L * ‖y - y'‖ := by
  let c : ℂ := S.base.stateCenter
  let p : ComplexSpace S.ordinaryDimension := complexify S.base.parameterCenter
  let K : Set (OneRatePoint S.ordinaryDimension) :=
    ({(1 : ℂ)} : Set ℂ) ×ˢ
      (Metric.closedBall c (3 * R.stateRadius / 4) ×ˢ
        Metric.closedBall p (R.parameterRadius / 2))
  have hKcompact : IsCompact K := by
    exact isCompact_singleton.prod
      ((isCompact_closedBall c (3 * R.stateRadius / 4)).prod
        (isCompact_closedBall p (R.parameterRadius / 2)) )
  have hKsub : K ⊆ rectBox R := by
    rintro ⟨t, z, η⟩ ⟨ht, hz, hη⟩
    simp only [Set.mem_singleton_iff] at ht
    subst t
    simp only [rectBox, oneRateBox]
    refine ⟨⟨1, ?_, ?_⟩, ?_, ?_⟩
    · norm_num
    · simpa using R.time_positive
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz
      change ‖z - (S.base.stateCenter : ℂ)‖ < R.stateRadius
      have hr : 0 < R.stateRadius := R.state_positive
      dsimp [c] at hz
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm] at hη
      change ‖η - complexify S.base.parameterCenter‖ < R.parameterRadius
      dsimp [p] at hη
      linarith [R.parameter_positive]
  have hKcont : ContinuousOn R.flow K := by
    intro x hx
    exact (R.flow_analytic x (hKsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hKcont
  let B : ℝ := max M 0
  have hBnonneg : 0 ≤ B := le_max_right M 0
  have hBbound : ∀ x ∈ K, ‖R.flow x‖ ≤ B := by
    intro x hx
    exact (hM x hx).trans (le_max_left M 0)
  refine ⟨4 * B / R.stateRadius, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) hBnonneg) R.state_positive.le
  · intro η hη y y' hy hy'
    let f : ℂ → ℂ := fun z => R.flow ((1 : ℂ), z, η)
    have hf : AnalyticOnNhd ℂ f (Metric.ball c R.stateRadius) := by
      intro z hz
      have hmem : ((1 : ℂ), z, η) ∈ rectBox R := by
        simp only [rectBox, oneRateBox]
        refine ⟨⟨1, ?_, ?_⟩, ?_, ?_⟩
        · norm_num
        · simpa using R.time_positive
        · simpa [Metric.mem_ball, dist_eq_norm, c] using hz
        · change ‖η - complexify S.base.parameterCenter‖ < R.parameterRadius
          linarith [R.parameter_positive]
      have hg : AnalyticAt ℂ (fun w : ℂ => ((1 : ℂ), w, η)) z := by
        exact analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact AnalyticAt.comp (R.flow_analytic _ hmem) hg
    have hvalue : ∀ z ∈ Metric.closedBall c (3 * R.stateRadius / 4), ‖f z‖ ≤ B := by
      intro z hz
      have hmem : ((1 : ℂ), z, η) ∈ K := by
        refine ⟨Set.mem_singleton_iff.mpr rfl, ?_, ?_⟩
        · simpa [Metric.mem_closedBall, dist_eq_norm, c] using hz
        · simpa [Metric.mem_closedBall, dist_eq_norm, p] using hη
      simpa [f] using hBbound ((1 : ℂ), z, η) hmem
    have hr4 : 0 < R.stateRadius / 4 := div_pos R.state_positive (by norm_num)
    have hderiv : ∀ z ∈ Metric.closedBall c (R.stateRadius / 2),
        ‖deriv f z‖ ≤ 4 * B / R.stateRadius := by
      intro z hz
      have hz' : dist z c ≤ R.stateRadius / 2 := by
        simpa [Metric.mem_closedBall] using hz
      have hsub : closure (Metric.ball z (R.stateRadius / 4)) ⊆
          Metric.ball c R.stateRadius := by
        rw [closure_ball _ hr4.ne']
        intro w hw
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball]
        calc
          dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
          _ ≤ R.stateRadius / 4 + R.stateRadius / 2 := add_le_add hw hz'
          _ < R.stateRadius := by linarith [R.state_positive]
      have hsubB : closure (Metric.ball z (R.stateRadius / 4)) ⊆
          Metric.closedBall c (3 * R.stateRadius / 4) := by
        rw [closure_ball _ hr4.ne']
        intro w hw
        rw [Metric.mem_closedBall] at hw ⊢
        calc
          dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
          _ ≤ R.stateRadius / 4 + R.stateRadius / 2 := add_le_add hw hz'
          _ = 3 * R.stateRadius / 4 := by ring
      have hdiff : DifferentiableOn ℂ f (Metric.ball c R.stateRadius) :=
        fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
      have hd : DiffContOnCl ℂ f (Metric.ball z (R.stateRadius / 4)) :=
        (hdiff.mono hsub).diffContOnCl
      have hC : ∀ w ∈ Metric.sphere z (R.stateRadius / 4), ‖f w‖ ≤ B := by
        intro w hw
        apply hvalue w (hsubB ?_)
        rw [closure_ball _ hr4.ne']
        exact Metric.sphere_subset_closedBall hw
      have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hd hC
      have heq : B / (R.stateRadius / 4) = 4 * B / R.stateRadius := by
        field_simp
      rw [heq] at hest
      exact hest
    have hdiffClosed : ∀ z ∈ Metric.closedBall c (R.stateRadius / 2), DifferentiableAt ℂ f z := by
      intro z hz
      have hzball : z ∈ Metric.ball c R.stateRadius := by
        rw [Metric.mem_closedBall] at hz
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt hz (by linarith [R.state_positive])
      exact (hf z hzball).differentiableAt
    have hyset : y ∈ Metric.closedBall c (R.stateRadius / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, c] using hy
    have hy'set : y' ∈ Metric.closedBall c (R.stateRadius / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, c] using hy'
    exact (convex_closedBall c (R.stateRadius / 2)).norm_image_sub_le_of_norm_deriv_le
      hdiffClosed hderiv hy'set hyset

end Hilbert16.OneRateLayers
