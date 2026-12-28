import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Ring.Units
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.TrialContraction
/-! # The common analytic branch on prescribed trial tubes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric ContinuousLinearMap
open scoped Topology

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The uniquely corrected roots give one analytic graph on the prescribed
parameter room. At each root the unknown derivative is invertible, and a
local analytic inverse gives the same root by uniqueness in the tube.
Source lines `05-elimination.tex:528–567`. -/
theorem analytic_trial_graph (equation : U × V → V) (parameters : Set U)
    (openRoom : IsOpen parameters) (center : U → V) (centerContinuous : ContinuousOn center parameters)
    (J : U → V ≃L[ℝ] V) (radius : ℝ) (positive : 0 < radius)
    (analytic : ∀ q ∈ parameters, ∀ v ∈ closedBall (center q) radius,
      AnalyticAt ℝ equation (q, v))
    (close : ∀ q ∈ parameters, ∀ v ∈ closedBall (center q) radius,
      ‖((J q).symm : V →L[ℝ] V) ∘L fderiv ℝ (fun w => equation (q, w)) v - 1‖ ≤ 1 / 2)
    (residual : ∀ q ∈ parameters, ‖(J q).symm (equation (q, center q))‖ < radius / 2) :
    ∃ branch : U → V, AnalyticOnNhd ℝ branch parameters ∧
      ∀ q ∈ parameters, branch q ∈ ball (center q) radius ∧ equation (q, branch q) = 0 ∧
        dist (branch q) (center q) ≤ 2 * ‖(J q).symm (equation (q, center q))‖ ∧
        (fderiv ℝ (fun w => equation (q, w)) (branch q)).IsInvertible ∧
        ∀ v ∈ closedBall (center q) radius, equation (q, v) = 0 → v = branch q := by
  classical
  have slice (q : U) (hq : q ∈ parameters) (v : V) (hv : v ∈ closedBall (center q) radius) :
      DifferentiableAt ℝ (fun w => equation (q, w)) v := by
    have pair : AnalyticAt ℝ (fun w : V => (q, w)) v := analyticAt_const.prod analyticAt_id
    exact ((analytic q hq v hv).comp pair).differentiableAt
  have existsRoot (q : U) (hq : q ∈ parameters) :=
    root_in_trial_tube (fun w => equation (q, w)) (center q) (J q) radius positive
      (slice q hq) (close q hq) (residual q hq)
  let branch (q : U) := if hq : q ∈ parameters then (existsRoot q hq).choose else center q
  have properties (q : U) (hq : q ∈ parameters) :
      branch q ∈ ball (center q) radius ∧ equation (q, branch q) = 0 ∧
      dist (branch q) (center q) ≤ 2 * ‖(J q).symm (equation (q, center q))‖ ∧
      ∀ v ∈ closedBall (center q) radius, equation (q, v) = 0 → v = branch q := by
    simpa only [branch, dite_eq_left hq] using (existsRoot q hq).choose_spec
  have unknownRegular (q : U) (hq : q ∈ parameters) :
      (fderiv ℝ (fun w => equation (q, w)) (branch q)).IsInvertible := by
    let D := fderiv ℝ (fun w => equation (q, w)) (branch q)
    let M := ((J q).symm : V →L[ℝ] V) ∘L D
    have near : ‖1 - M‖ < 1 := by
      rw [norm_sub_rev]
      exact (close q hq (branch q) (ball_subset_closedBall (properties q hq).1)).trans_lt (by norm_num)
    have contracted : M.IsInvertible := by
      refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ V (Units.oneSub (1 - M) near), ?_⟩
      ext w
      simp [Units.val_oneSub]
    have same : D = (J q : V →L[ℝ] V) ∘L M := by
      ext w
      simp [M]
    change D.IsInvertible
    rw [same]
    exact isInvertible_equiv.comp contracted
  refine ⟨branch, ?_, fun q hq => ?_⟩
  · intro q hq
    let point : V × U := (branch q, q)
    let physical (x : V × U) := equation (x.2, x.1)
    let full (x : V × U) := (physical x, x.2)
    have physicalAnalytic : AnalyticAt ℝ physical point := by
      have swap : AnalyticAt ℝ (fun x : V × U => (x.2, x.1)) point :=
        ((snd ℝ V U).prod (fst ℝ V U)).analyticAt _
      exact (analytic q hq (branch q) (ball_subset_closedBall (properties q hq).1)).comp_of_eq swap rfl
    have unknown : fderiv ℝ physical point ∘L inl ℝ V U =
        fderiv ℝ (fun w => equation (q, w)) (branch q) :=
      (physicalAnalytic.differentiableAt.hasFDerivAt.comp (branch q)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (branch q) q)).fderiv.symm
    have unknownInv : (fderiv ℝ physical point ∘L inl ℝ V U).IsInvertible := by
      rw [unknown]
      exact unknownRegular q hq
    obtain ⟨equiv, derivative⟩ := (retained_inputs_inverse physicalAnalytic.differentiableAt unknownInv).1
    have fullAnalytic : AnalyticAt ℝ full point := physicalAnalytic.prod ((snd ℝ V U).analyticAt _)
    have strict : HasStrictFDerivAt full equiv.toContinuousLinearMap point := by
      rw [derivative]
      exact fullAnalytic.hasStrictFDerivAt
    let localMap := strict.toOpenPartialHomeomorph full
    have atPoint : point ∈ localMap.source := strict.mem_toOpenPartialHomeomorph_source
    have hit : full point = (0, q) := Prod.ext (properties q hq).2.1 rfl
    have inverseAnalytic : AnalyticAt ℝ localMap.symm ((0 : V), q) := by
      rw [← hit]
      exact localMap.analyticAt_symm' atPoint fullAnalytic derivative.symm
    let target (p : U) := ((0 : V), p)
    have targetAnalytic : AnalyticAt ℝ target q := analyticAt_const.prod analyticAt_id
    let nearby (p : U) := (localMap.symm (target p)).1
    have nearbyAnalytic : AnalyticAt ℝ nearby q :=
      ((fst ℝ V U).analyticAt _).comp (inverseAnalytic.comp targetAnalytic)
    have agrees : nearby q = branch q := by
      change (localMap.symm (0, q)).1 = _
      rw [← hit]
      exact congrArg Prod.fst (localMap.left_inv atPoint)
    have targetRoom : ∀ᶠ p in 𝓝 q, target p ∈ localMap.target := by
      have inTarget : target q ∈ localMap.target := by
        rw [show target q = full point from hit.symm]
        exact strict.image_mem_toOpenPartialHomeomorph_target
      exact targetAnalytic.continuousAt.preimage_mem_nhds (localMap.open_target.mem_nhds inTarget)
    have nearCenter : ∀ᶠ p in 𝓝 q, nearby p ∈ closedBall (center p) radius := by
      have distance := nearbyAnalytic.continuousAt.dist
        ((centerContinuous q hq).continuousAt (openRoom.mem_nhds hq))
      have initial : dist (nearby q) (center q) < radius := by
        rw [agrees]
        exact mem_ball.mp (properties q hq).1
      exact (distance.eventually (gt_mem_nhds initial)).mono fun _ hv => mem_closedBall.mpr hv.le
    apply nearbyAnalytic.congr
    filter_upwards [openRoom.mem_nhds hq, targetRoom, nearCenter] with p hp ht hv
    have right : full (localMap.symm (target p)) = target p := localMap.right_inv ht
    have param : (localMap.symm (target p)).2 = p := congrArg Prod.snd right
    have zero : equation (p, nearby p) = 0 := by
      have value : equation ((localMap.symm (target p)).2, nearby p) = 0 := congrArg Prod.fst right
      rwa [param] at value
    exact (properties p hp).2.2.2 _ hv zero
  · obtain ⟨inside, solved, bound, unique⟩ := properties q hq
    exact ⟨inside, solved, bound, unknownRegular q hq, unique⟩

#print axioms analytic_trial_graph

end Hilbert16.CleanRoom
