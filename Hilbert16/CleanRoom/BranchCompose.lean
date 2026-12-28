import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.TrialEquation
/-! # Variation of the selected root along an affine family of parameters -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem analyticAt_append_left {a e N : ℕ} {f : Space (a + e) → Space N} {y : Space a}
    {v : Space e} (hf : AnalyticAt ℝ f (Fin.append y v)) :
    AnalyticAt ℝ (fun w => f (Fin.append w v)) y := by
  let append := (appendCoordinates a e).toContinuousLinearEquiv.toContinuousLinearMap
  have pair : AnalyticAt ℝ (fun w : Space a => ((w, v) : Space a × Space e)) y :=
    analyticAt_id.prod analyticAt_const
  have joined : AnalyticAt ℝ (fun w : Space a => append (w, v)) y :=
    (append.analyticAt _).comp_of_eq pair rfl
  exact hf.comp_of_eq joined rfl

/-- The selected root read along a map with constant derivative `Φ`
(for instance the freezing of some inputs) varies on a convex set by at
most `2 ‖J₀⁻¹‖ M` times the distance, where `M` bounds the derivative of
the equations along the same map at the root.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:319–332,495–506,528–567`. -/
theorem branch_comp_norm_sub_le {p p' q : ℕ} {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) {φ : Space p' → Space p} {Φ : Space p' →L[ℝ] Space p}
    (hφ : ∀ z, HasFDerivAt φ Φ z) {S : Set (Space p')} (convex : Convex ℝ S)
    (sub : MapsTo φ S P.sourceDomain) {M : ℝ}
    (bound : ∀ y ∈ S,
      ‖fderiv ℝ (fun z => P.equation (Fin.append (φ z) (B.value (φ y)))) y‖ ≤ M)
    {y y₀ : Space p'} (hy : y ∈ S) (hy₀ : y₀ ∈ S) :
    ‖B.value (φ y) - B.value (φ y₀)‖ ≤
      2 * ‖P.linearization.symm.toContinuousLinearMap‖ * M * ‖y - y₀‖ := by
  have slice : ∀ x ∈ S,
      HasFDerivAt (fun w => P.equation (Fin.append w (B.value (φ x))))
        (fderiv ℝ (fun w => P.equation (Fin.append w (B.value (φ x)))) (φ x)) (φ x) := by
    intro x hx
    have near : B.value (φ x) ∈ closedBall P.root P.radius :=
      closedBall_subset_closedBall (by linarith [P.radius_positive]) (B.inside _ (sub hx))
    have mem : Fin.append (φ x) (B.value (φ x)) ∈ P.ambient := P.full_room _ (sub hx) _ near
    exact (analyticAt_append_left (P.analytic _ mem)).differentiableAt.hasFDerivAt
  have deriv : ∀ x ∈ S,
      ‖fderiv ℝ (B.value ∘ φ) x‖ ≤ 2 * ‖P.linearization.symm.toContinuousLinearMap‖ * M := by
    intro x hx
    have hv : HasFDerivAt B.value (fderiv ℝ B.value (φ x)) (φ x) :=
      (B.analytic _ (sub hx)).differentiableAt.hasFDerivAt
    have chain : fderiv ℝ (fun z => P.equation (Fin.append (φ z) (B.value (φ x)))) x =
        (fderiv ℝ (fun w => P.equation (Fin.append w (B.value (φ x)))) (φ x)).comp Φ :=
      ((slice x hx).comp x (hφ x)).fderiv
    have b := bound x hx
    rw [chain] at b
    rw [(hv.comp x (hφ x)).fderiv, B.first_derivative _ (sub hx), ContinuousLinearMap.neg_comp,
      norm_neg, ContinuousLinearMap.comp_assoc]
    calc _ ≤ ‖(B.jacobian (φ x)).symm.toContinuousLinearMap‖ *
          ‖(fderiv ℝ (fun w => P.equation (Fin.append w (B.value (φ x)))) (φ x)).comp Φ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * ‖P.linearization.symm.toContinuousLinearMap‖) * M :=
          mul_le_mul (B.inverse_bound _ (sub hx)) b (norm_nonneg _) (by positivity)
  have diff : ∀ x ∈ S, DifferentiableAt ℝ (B.value ∘ φ) x :=
    fun x hx => (B.analytic _ (sub hx)).differentiableAt.comp x (hφ x).differentiableAt
  exact convex.norm_image_sub_le_of_norm_fderiv_le diff deriv hy₀ hy

/-- Closeness at one center of a convex set of size `δ` gives closeness on
the whole set, read along the map `φ`. -/
theorem branch_comp_near {p p' q : ℕ} {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) {φ : Space p' → Space p} {Φ : Space p' →L[ℝ] Space p}
    (hφ : ∀ z, HasFDerivAt φ Φ z) {S : Set (Space p')} (convex : Convex ℝ S)
    (sub : MapsTo φ S P.sourceDomain) {M δ ε : ℝ} {w : Space q}
    (bound : ∀ y ∈ S,
      ‖fderiv ℝ (fun z => P.equation (Fin.append (φ z) (B.value (φ y)))) y‖ ≤ M)
    {y₀ : Space p'} (hy₀ : y₀ ∈ S) (center : ‖B.value (φ y₀) - w‖ ≤ ε)
    (size : ∀ y ∈ S, ‖y - y₀‖ ≤ δ) (hM : 0 ≤ M) {y : Space p'} (hy : y ∈ S) :
    ‖B.value (φ y) - w‖ ≤ ε + 2 * ‖P.linearization.symm.toContinuousLinearMap‖ * M * δ := by
  have step := branch_comp_norm_sub_le B hφ convex sub bound hy hy₀
  have far : 2 * ‖P.linearization.symm.toContinuousLinearMap‖ * M * ‖y - y₀‖ ≤
      2 * ‖P.linearization.symm.toContinuousLinearMap‖ * M * δ :=
    mul_le_mul_of_nonneg_left (size y hy) (by positivity)
  calc ‖B.value (φ y) - w‖ = ‖(B.value (φ y) - B.value (φ y₀)) + (B.value (φ y₀) - w)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖B.value (φ y) - B.value (φ y₀)‖ + ‖B.value (φ y₀) - w‖ := norm_add_le _ _
    _ ≤ _ := by linarith

#print axioms analyticAt_append_left
#print axioms branch_comp_norm_sub_le
#print axioms branch_comp_near

end Hilbert16.CleanRoom
