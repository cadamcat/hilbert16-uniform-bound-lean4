import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.RectFieldSchwarz
/-!
# State Lipschitz bound of the rectified field
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `g z = R.field ((t, z, η), E)` is differentiable on `ball c R.stateRadius` (`R.field_analytic`; box membership from `ht`, `hη`) with `‖g‖ ≤ K = 2 * R.bound / R.fastRadius * ‖E‖` there (`rectField_norm_le`). For `‖z - c‖ < R.stateRadius / 2`, `closedBall z (R.stateRadius / 4) ⊆ ball c R.stateRadius`, so Cauchy's estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `‖deriv g z‖ ≤ 4 K / R.stateRadius`. Conclude on the convex ball by `Convex.norm_image_sub_le_of_norm_deriv_le`. -/
/-- On the half state disk the rectified field is Lipschitz in the state with constant proportional to the fast size. -/
theorem rectField_lipschitz {S : LayerSpec} (R : LayerRectification S) {t : ℂ}
    (ht : ∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < R.timeRadius)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.base.parameterCenter‖ < R.parameterRadius) {y y' : ℂ}
    (hy : ‖y - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 2)
    (hy' : ‖y' - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 2)
    {E : ComplexSpace (layerFastDimension S)} (hE : ‖E‖ < R.fastRadius) :
    ‖R.field ((t, y, η), E) - R.field ((t, y', η), E)‖ ≤
      8 * R.bound / (R.fastRadius * R.stateRadius) * ‖E‖ * ‖y - y'‖ := by
  let c : ℂ := S.base.stateCenter
  let f : ℂ → ℂ := fun z => R.field ((t, z, η), E)
  let M : ℝ := 2 * R.bound / R.fastRadius * ‖E‖
  let C : ℝ := 8 * R.bound / (R.fastRadius * R.stateRadius) * ‖E‖
  have hbox : ∀ z ∈ Metric.ball c R.stateRadius, (t, z, η) ∈ rectBox R := by
    intro z hz
    have hz' : ‖z - (S.base.stateCenter : ℂ)‖ < R.stateRadius := by
      simpa [c, Metric.mem_ball, dist_eq_norm] using hz
    change (∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < R.timeRadius) ∧
      ‖z - (S.base.stateCenter : ℂ)‖ < R.stateRadius ∧
      ‖η - complexify S.base.parameterCenter‖ < R.parameterRadius
    exact ⟨ht, hz', hη⟩
  have hf : AnalyticOnNhd ℂ f (Metric.ball c R.stateRadius) := by
    intro z hz
    have hfield := R.field_analytic ((t, z, η), E) ⟨hbox z hz, hE⟩
    have hmap : AnalyticAt ℂ (fun w : ℂ => ((t, w, η), E)) z :=
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)).prod analyticAt_const
    exact AnalyticAt.comp (g := R.field) hfield hmap
  have hbound : ∀ z ∈ Metric.ball c R.stateRadius, ‖f z‖ ≤ M := by
    intro z hz
    simpa [f, M] using rectField_norm_le R (hbox z hz) hE
  have hderiv : ∀ z ∈ Metric.ball c (R.stateRadius / 2), ‖deriv f z‖ ≤ C := by
    intro z hz
    let δ : ℝ := R.stateRadius / 4
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity [R.state_positive]
    have hzc : dist z c < R.stateRadius / 2 := by
      simpa [Metric.mem_ball, dist_comm] using hz
    have hsub : closure (Metric.ball z δ) ⊆ Metric.ball c R.stateRadius := by
      rw [closure_ball _ hδ.ne']
      intro w hw
      rw [Metric.mem_closedBall] at hw
      have hwz : dist w z ≤ δ := by simpa [dist_comm] using hw
      have hwc : dist w c < R.stateRadius := calc
        dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
        _ ≤ δ + R.stateRadius / 2 := add_le_add hwz hzc.le
        _ < R.stateRadius := by dsimp [δ]; linarith [R.state_positive]
      simpa [Metric.mem_ball, dist_comm] using hwc
    have hdiff : DifferentiableOn ℂ f (Metric.ball c R.stateRadius) := by
      intro w hw
      exact (hf w hw).differentiableAt.differentiableWithinAt
    have hd : DiffContOnCl ℂ f (Metric.ball z δ) := (hdiff.mono hsub).diffContOnCl
    have hsphere : ∀ w ∈ Metric.sphere z δ, ‖f w‖ ≤ M := by
      intro w hw
      apply hbound w
      apply hsub
      rw [closure_ball _ hδ.ne']
      exact Metric.sphere_subset_closedBall hw
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
    have hcoeff : M / δ = C := by
      dsimp [M, δ, C]
      have hfast : R.fastRadius ≠ 0 := R.fast_positive.ne'
      have hstate : R.stateRadius ≠ 0 := R.state_positive.ne'
      field_simp
      <;> ring
    calc
      ‖deriv f z‖ ≤ M / δ := hcauchy
      _ = C := hcoeff
  have hdiffHalf : ∀ z ∈ Metric.ball c (R.stateRadius / 2), DifferentiableAt ℂ f z := by
    intro z hz
    have hzfull : z ∈ Metric.ball c R.stateRadius := by
      rw [Metric.mem_ball] at hz ⊢
      linarith [R.state_positive]
    exact (hf z hzfull).differentiableAt
  have hyMem : y ∈ Metric.ball c (R.stateRadius / 2) := by
    simpa [c, Metric.mem_ball, dist_eq_norm] using hy
  have hy'Mem : y' ∈ Metric.ball c (R.stateRadius / 2) := by
    simpa [c, Metric.mem_ball, dist_eq_norm] using hy'
  have hLipschitz := (convex_ball c (R.stateRadius / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiffHalf hderiv hy'Mem hyMem
  simpa [f, c, C] using hLipschitz

end Hilbert16.OneRateLayers
