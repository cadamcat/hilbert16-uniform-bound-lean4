import Hilbert16.AdditiveB.Pending.ResidualDomainOpen
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.PrimitiveModels
/-! # Residual entries are analytic on the residual domain -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The ordinary state derivative is the partial derivative in the state coordinate. -/
private lemma deriv_state_eq_fderiv {S : AdditiveBSpec} {f : AdditiveBPoint S → ℂ}
    {x : AdditiveBPoint S} (hf : DifferentiableAt ℂ f x) :
    deriv (fun u => f (x.1, u)) x.2 = fderiv ℂ f x (0, 1) := by
  let L : ℂ → AdditiveBPoint S := fun u => (x.1, u)
  have hL : DifferentiableAt ℂ L x.2 :=
    (differentiableAt_const x.1).prodMk differentiableAt_id
  have h_comp : deriv (fun u => f (x.1, u)) x.2 = (fderiv ℂ f x) (fderiv ℂ L x.2 1) := by
    change fderiv ℂ (f ∘ L) x.2 1 = _
    rw [fderiv_comp (x := x.2) hf hL]
    rfl
  rw [h_comp]
  have hL_eq : fderiv ℂ L x.2 =
      (fderiv ℂ (fun _ : ℂ => x.1) x.2).prod (fderiv ℂ id x.2) :=
    DifferentiableAt.fderiv_prodMk (differentiableAt_const x.1) differentiableAt_id
  rw [hL_eq]
  simp

/-- The state derivative of a function analytic on an open set is analytic there. -/
private lemma analyticOnNhd_stateDeriv {S : AdditiveBSpec} {f : AdditiveBPoint S → ℂ}
    {U : Set (AdditiveBPoint S)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x => deriv (fun u => f (x.1, u)) x.2) U := by
  have hev : AnalyticOnNhd ℂ (fun x => fderiv ℂ f x (0, 1)) U := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : AdditiveBPoint S)).comp_analyticOnNhd hf.fderiv)
  exact AnalyticOnNhd.congr hU hev
    (fun x hx => (deriv_state_eq_fderiv (hf x hx).differentiableAt).symm)

/-- Iterated state derivatives of an analytic function on an open set are analytic. -/
private lemma analyticOnNhd_iteratedDeriv_state {S : AdditiveBSpec} (n : ℕ)
    {f : AdditiveBPoint S → ℂ} {U : Set (AdditiveBPoint S)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv n (fun u => f (x.1, u)) x.2) U := by
  induction n with
  | zero =>
    have h_eq : (fun x : AdditiveBPoint S => iteratedDeriv 0 (fun u => f (x.1, u)) x.2) = f := by
      ext x
      simp [iteratedDeriv_zero]
    rw [h_eq]
    exact hf
  | succ n IH =>
    have h_step := analyticOnNhd_stateDeriv hU IH
    have h_eq : (fun x : AdditiveBPoint S => iteratedDeriv (n + 1) (fun u => f (x.1, u)) x.2) =
        (fun x => deriv (fun u => iteratedDeriv n (fun v => f ((x.1, u).1, v)) (x.1, u).2) x.2) := by
      ext x
      exact congr_fun iteratedDeriv_succ x.2
    rw [h_eq]
    exact h_step

/-- Every residual entry (an ordinary state derivative of a transformation or drift
coefficient) is analytic on the residual domain. Source: `06-additive.tex:285–294,735–741`. -/
theorem residual_entry_analytic {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (e : AdditiveBSlowEntry S) (upper : Bool) (q R : ℝ) (hq : T.geometry.threshold < q)
    (hR : 4 * q < R) :
    AnalyticOnNhd ℂ (T.entry e upper q R)
      (additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper q R) := by
  have hU := isOpen_additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
    T.stateRadius upper q R
  cases he : e.transform
  · have hg : AnalyticOnNhd ℂ (T.driftCoefficient upper q R e.index) _ :=
      T.drift_analytic upper q R e.index hq hR
    have h_entry : T.entry e upper q R =
        fun x => iteratedDeriv e.stateOrder
          (fun u => T.driftCoefficient upper q R e.index (x.1, u)) x.2 := by
      ext x
      simp [AdditiveBResidualTransformation.entry, he]
    rw [h_entry]
    exact analyticOnNhd_iteratedDeriv_state e.stateOrder hU hg
  · have hg : AnalyticOnNhd ℂ (T.transformCoefficient upper q R e.index) _ :=
      T.transform_analytic upper q R e.index hq hR
    have h_entry : T.entry e upper q R =
        fun x => iteratedDeriv e.stateOrder
          (fun u => T.transformCoefficient upper q R e.index (x.1, u)) x.2 := by
      ext x
      simp [AdditiveBResidualTransformation.entry, he]
    rw [h_entry]
    exact analyticOnNhd_iteratedDeriv_state e.stateOrder hU hg

end Hilbert16.AdditiveB
