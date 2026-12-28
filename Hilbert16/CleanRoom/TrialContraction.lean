import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
/-! # The regular root on its prescribed trial tube -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric ContinuousLinearMap
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual inverse on the normalized trial tube pays the same fixed
loss as the center inverse. Source lines `05-elimination.tex:203–219,558–566`. -/
theorem trial_jacobian_inverse_bound (J : V ≃L[ℝ] V) (D : V →L[ℝ] V)
    (invertible : D.IsInvertible) (close : ‖(J.symm : V →L[ℝ] V) ∘L D - 1‖ ≤ 1 / 2) :
    ‖D.inverse‖ ≤ 2 * ‖J.symm.toContinuousLinearMap‖ := by
  let M := (J.symm : V →L[ℝ] V) ∘L D
  have split : D.inverse = J.symm.toContinuousLinearMap - (M - 1) ∘L D.inverse := by
    apply ContinuousLinearMap.ext
    intro y
    change D.inverse y = J.symm y - (J.symm (D (D.inverse y)) - D.inverse y)
    rw [invertible.self_apply_inverse, sub_sub_cancel]
  have productBound : ‖(M - 1) ∘L D.inverse‖ ≤ 1 / 2 * ‖D.inverse‖ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right close (norm_nonneg _))
  have estimate : ‖D.inverse‖ ≤ ‖J.symm.toContinuousLinearMap‖ + 1 / 2 * ‖D.inverse‖ := calc
    _ = ‖J.symm.toContinuousLinearMap - (M - 1) ∘L D.inverse‖ :=
      congrArg (fun L : V →L[ℝ] V => ‖L‖) split
    _ ≤ ‖J.symm.toContinuousLinearMap‖ + ‖(M - 1) ∘L D.inverse‖ := norm_sub_le _ _
    _ ≤ ‖J.symm.toContinuousLinearMap‖ + 1 / 2 * ‖D.inverse‖ := add_le_add le_rfl productBound
  linarith

variable [CompleteSpace V]

/-- Freeze the inverse of the center Jacobian. A half-unit derivative
bound for the resulting contraction and a residual smaller than half
the radius give a unique root strictly inside the trial tube.
Source lines `05-elimination.tex:528–565`. -/
theorem root_in_trial_tube (equation : V → V) (center : V) (J : V ≃L[ℝ] V)
    (radius : ℝ) (positive : 0 < radius)
    (smooth : ∀ v ∈ closedBall center radius, DifferentiableAt ℝ equation v)
    (close : ∀ v ∈ closedBall center radius,
      ‖(J.symm : V →L[ℝ] V) ∘L fderiv ℝ equation v - 1‖ ≤ 1 / 2)
    (residual : ‖J.symm (equation center)‖ < radius / 2) :
    ∃ root ∈ ball center radius, equation root = 0 ∧
      dist root center ≤ 2 * ‖J.symm (equation center)‖ ∧
      ∀ v ∈ closedBall center radius, equation v = 0 → v = root := by
  let room := closedBall center radius
  let step (v : V) := v - J.symm (equation v)
  have centerInside : center ∈ room := mem_closedBall_self positive.le
  have stepDiff (v : V) (hv : v ∈ room) : HasFDerivAt step
      (1 - (J.symm : V →L[ℝ] V) ∘L fderiv ℝ equation v) v :=
    (hasFDerivAt_id v).sub (J.symm.toContinuousLinearMap.hasFDerivAt.comp v (smooth v hv).hasFDerivAt)
  have stepBound (v : V) (hv : v ∈ room) : ‖fderiv ℝ step v‖ ≤ 1 / 2 := by
    rw [(stepDiff v hv).fderiv, norm_sub_rev]
    exact close v hv
  have contractDistance (v w : V) (hv : v ∈ room) (hw : w ∈ room) :
      dist (step v) (step w) ≤ 1 / 2 * dist v w := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall center radius).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (stepDiff z hz).differentiableAt) stepBound hw hv
  have centerMove : dist (step center) center = ‖J.symm (equation center)‖ := by
    rw [dist_eq_norm]
    change ‖center - J.symm (equation center) - center‖ = _
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  have stays : MapsTo step room room := by
    intro v hv
    apply mem_closedBall.mpr
    calc
      dist (step v) center ≤ dist (step v) (step center) + dist (step center) center :=
        dist_triangle _ _ _
      _ ≤ 1 / 2 * dist v center + ‖J.symm (equation center)‖ := by
        rw [centerMove]
        exact add_le_add (contractDistance v center hv centerInside) le_rfl
      _ ≤ radius := by linarith [mem_closedBall.mp hv]
  let initial : room := ⟨center, centerInside⟩
  let _ : Nonempty room := ⟨initial⟩
  let _ : CompleteSpace room := isClosed_closedBall.completeSpace_coe
  let iterate (v : room) : room := ⟨step v, stays v.property⟩
  have contract : ContractingWith (1 / 2 : ℝ≥0) iterate := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (step (v : V)) (step (w : V)) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (v : V) (w : V)
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      contractDistance v w v.property w.property
  let selected := contract.fixedPoint iterate
  have fixed : step selected = selected := congrArg Subtype.val (contract.fixedPoint_isFixedPt (f := iterate)).eq
  have displacement : dist (selected : V) center ≤ 2 * ‖J.symm (equation center)‖ := by
    have h := contract.dist_fixedPoint_le initial
    change dist center (selected : V) ≤ dist center (step center) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) at h
    calc
      _ = dist center (selected : V) := dist_comm _ _
      _ ≤ _ := h
      _ = _ := by
        rw [dist_comm center (step center), centerMove]
        norm_num
        ring
  have equationZero : equation selected = 0 := by
    apply J.symm.injective
    rw [J.symm.map_zero]
    exact sub_eq_self.mp fixed
  refine ⟨selected, mem_ball.mpr (displacement.trans_lt (by linarith)), equationZero, displacement, ?_⟩
  intro v hv zero
  let point : room := ⟨v, hv⟩
  have fixedPoint : Function.IsFixedPt iterate point := by
    apply Subtype.ext
    change step v = v
    simp only [step, zero, map_zero, sub_zero]
  exact congrArg Subtype.val (contract.fixedPoint_unique fixedPoint)

#print axioms trial_jacobian_inverse_bound
#print axioms root_in_trial_tube

end Hilbert16.CleanRoom
