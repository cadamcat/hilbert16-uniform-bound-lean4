import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MovingTubes
/-! # The paid local Taylor trial at a nonreal comparison sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

/-- A strict residual on the actual Taylor center at one nonreal
sample persists on a small independent source room. The whole fixed
Taylor ball stays in the old tube and the residual bound keeps the specified constant.
Source: `04-calculus.tex:825–855,889–925`. -/
theorem localTrial_from_residual {p q N : ℕ} (E : ComplexTubeEquation p q)
    {y : ComplexSpace p} (hy : y ∈ E.sourceDomain) (order : 0 < N)
    (reference : ℝ → Space q) (anchor height : ℝ)
    (smooth : ContDiffAt ℝ N reference anchor) (nonreal : height ≠ 0)
    {radius slope : ℝ} (radiusPos : 0 < radius) (slopePos : 0 < slope)
    (radiusFits : 2 * ‖E.linearization.symm.toContinuousLinearMap‖ * slope ≤ radius)
    (fullRoom : ∀ x ∈ closedBall (fun i => realTaylor (N - 1) (fun t => (reference t i : ℂ)) anchor height)
        (radius * |height| ^ N), (y, x) ∈ E.tube)
    (atSample : ‖E.equation (y, fun i => realTaylor (N - 1) (fun t => (reference t i : ℂ)) anchor height)‖ <
      slope * |height| ^ N) :
    ∃ (L : ComplexTubeEquation p q) (T : ComplexTubeTrial L N) (paid : ComplexTrialResidualBound T),
      L.sourcePoint = y ∧ L.sourceDomain ⊆ E.sourceDomain ∧ L.equation = E.equation ∧
        L.tube = E.tube ∧ L.linearization = E.linearization ∧ L.firstDomain = E.firstDomain ∩ L.sourceDomain ∧
        T.reference = (fun _ => reference) ∧ T.anchor = (fun _ => anchor) ∧
        T.height = (fun _ => height) ∧ T.constant = radius ∧ paid.constant = slope := by
  let center : ComplexSpace q := fun i =>
    realTaylor (N - 1) (fun t => (reference t i : ℂ)) anchor height
  let size := radius * |height| ^ N
  have pos : 0 < size := mul_pos radiusPos (pow_pos (abs_pos.mpr nonreal) _)
  have moving : ∀ᶠ z in 𝓝 y, ∀ x ∈ closedBall center size, (z, x) ∈ E.tube :=
    eventually_moving_broad_fiber_in_tube E.tube_open E.source_open hy id
      (fun _ => center) (fun _ => size) continuous_id.continuousOn continuousOn_const
      continuousOn_const pos fullRoom
  have centerAdmitted : (y, center) ∈ E.tube := fullRoom center (mem_closedBall_self pos.le)
  have pair : Continuous (fun z : ComplexSpace p => (z, center)) := continuous_id.prodMk continuous_const
  have residualContinuous : ContinuousAt (fun z => ‖E.equation (z, center)‖) y := by
    have old := E.smooth.continuousOn.continuousAt (E.tube_open.mem_nhds centerAdmitted)
    exact (old.comp_of_eq pair.continuousAt rfl).norm
  have residualNear : ∀ᶠ z in 𝓝 y, ‖E.equation (z, center)‖ < slope * |height| ^ N :=
    residualContinuous.eventually (Iio_mem_nhds atSample)
  have sourceNear : ∀ᶠ z in 𝓝 y, z ∈ E.sourceDomain := E.source_open.mem_nhds hy
  obtain ⟨U, within, openU, anchorU⟩ :=
    _root_.mem_nhds_iff.mp (sourceNear.and (moving.and residualNear))
  let L : ComplexTubeEquation p q := {
    sourceDomain := U
    source_open := openU
    sourcePoint := y
    source_contains := anchorU
    tube := E.tube
    tube_open := E.tube_open
    fiber_convex := fun z hz => E.fiber_convex z (within hz).1
    equation := E.equation
    smooth := E.smooth
    firstDomain := E.firstDomain ∩ U
    first_open := E.first_open.inter openU
    first_source := inter_subset_right
    holomorphic := E.holomorphic.mono fun _ hz => ⟨hz.1, hz.2.1⟩
    linearization := E.linearization
    derivative_close := fun z hz => E.derivative_close z (within hz).1
  }
  let T : ComplexTubeTrial L N := {
    order_positive := order
    reference := fun _ => reference
    anchor := fun _ => anchor
    reference_smooth := fun _ _ => smooth
    height := fun _ => height
    constant := radius
    constant_positive := radiusPos
    trial_room := by
      intro z hz x hx
      exact (within hz).2.1 x (by simpa only [Metric.mem_closedBall, dist_eq_norm, center, size] using hx)
  }
  let paid : ComplexTrialResidualBound T := {
    constant := slope
    constant_nonnegative := slopePos.le
    bound := fun _ hz => (within hz).2.2.le
    radius_fits := radiusFits
  }
  exact ⟨L, T, paid, rfl, fun _ hz => (within hz).1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms localTrial_from_residual

end Hilbert16.CleanRoom
