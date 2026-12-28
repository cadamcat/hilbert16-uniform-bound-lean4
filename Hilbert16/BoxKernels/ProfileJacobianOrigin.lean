import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.EulerRpowLog
import Hilbert16.BoxKernels.FramedDiagonalRates
/-!
# Identity Jacobian of the profile map at the origin

The zero-exponent change of variables multiplies each profile coordinate
by the exponential of its rate-weighted potential ratio. At the origin the
potential vanishes, so each coordinate differentiates to its own
projection and the Jacobian is the identity. This is the linear part the
profile inverse consumes.
Source: 10-terminal.tex:220–230.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {n : ℕ}

/-- The profile change of variables has identity Jacobian at the origin. -/
theorem profile_map_jacobian_at_origin
    (H R : Space n → ℝ) (r : Fin n → ℝ)
    (hH : AnalyticAt ℝ H (0 : Space n)) (hR : AnalyticAt ℝ R (0 : Space n))
    (hH0 : H 0 = 0) (hR0 : R 0 ≠ 0) :
    fderiv ℝ (fun X : Space n => fun j => X j * Real.exp (r j * (H X / R X)))
      (0 : Space n) = ContinuousLinearMap.id ℝ (Space n) := by
  have hHd : DifferentiableAt ℝ H (0 : Space n) := hH.differentiableAt
  have hRd : DifferentiableAt ℝ R (0 : Space n) := hR.differentiableAt
  have hQR : DifferentiableAt ℝ (fun X : Space n => H X / R X) (0 : Space n) := by
    fun_prop
  have hE0 : ∀ j : Fin n,
      Real.exp (r j * (H (0 : Space n) / R (0 : Space n))) = 1 := by
    intro j
    rw [hH0, zero_div, mul_zero, Real.exp_zero]
  have hdiff : ∀ j : Fin n, DifferentiableAt ℝ
      (fun X : Space n => X j * Real.exp (r j * (H X / R X))) (0 : Space n) := by
    intro j
    have d1 : DifferentiableAt ℝ (fun X : Space n => X j) (0 : Space n) :=
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt
        (0 : Space n)).differentiableAt
    have d2 : DifferentiableAt ℝ
        (fun X : Space n => Real.exp (r j * (H X / R X))) (0 : Space n) := by
      have e1 : DifferentiableAt ℝ (fun X : Space n => r j * (H X / R X))
          (0 : Space n) :=
        hQR.const_mul (r j)
      exact e1.exp
    exact d1.mul d2
  have hcoord : ∀ j : Fin n, fderiv ℝ
      (fun X : Space n => X j * Real.exp (r j * (H X / R X))) (0 : Space n)
      = ContinuousLinearMap.proj j := by
    intro j
    have d1 : DifferentiableAt ℝ (fun X : Space n => X j) (0 : Space n) :=
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt
        (0 : Space n)).differentiableAt
    have d2 : DifferentiableAt ℝ
        (fun X : Space n => Real.exp (r j * (H X / R X))) (0 : Space n) := by
      have e1 : DifferentiableAt ℝ (fun X : Space n => r j * (H X / R X))
          (0 : Space n) :=
        hQR.const_mul (r j)
      exact e1.exp
    have e := fderiv_fun_mul (c := fun X : Space n => X j)
      (d := fun X : Space n => Real.exp (r j * (H X / R X))) d1 d2
    have eX : (fun X : Space n => X j) (0 : Space n) = (0 : ℝ) := rfl
    have eE : (fun X : Space n => Real.exp (r j * (H X / R X))) (0 : Space n) = 1 :=
      hE0 j
    have ef : fderiv ℝ (fun X : Space n => X j) (0 : Space n)
        = ContinuousLinearMap.proj j := by
      have hPj : (fun X : Space n => X j)
          = ⇑(ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ) := by
        funext y
        rfl
      rw [hPj]
      exact (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).fderiv
    have e2 : fderiv ℝ (fun X : Space n => X j * Real.exp (r j * (H X / R X)))
        (0 : Space n)
        = (fun X : Space n => X j) (0 : Space n)
          • fderiv ℝ (fun X : Space n => Real.exp (r j * (H X / R X)))
            (0 : Space n)
          + (fun X : Space n => Real.exp (r j * (H X / R X))) (0 : Space n)
          • fderiv ℝ (fun X : Space n => X j) (0 : Space n) := by
      simpa only [] using e
    rw [e2, eX, eE, ef, zero_smul, one_smul, zero_add]
  have hpi : fderiv ℝ
      (fun X : Space n => fun j => X j * Real.exp (r j * (H X / R X)))
      (0 : Space n)
      = ContinuousLinearMap.pi (fun j => fderiv ℝ
        (fun X : Space n => X j * Real.exp (r j * (H X / R X)))
        (0 : Space n)) := by
    have e := fderiv_pi (𝕜 := ℝ) (x := (0 : Space n)) (fun j : Fin n => hdiff j)
    simpa only [] using e
  rw [hpi]
  have hfun : (fun j : Fin n => fderiv ℝ
      (fun X : Space n => X j * Real.exp (r j * (H X / R X))) (0 : Space n))
      = (fun j : Fin n => ContinuousLinearMap.proj j) := by
    funext j
    exact hcoord j
  rw [hfun]
  ext x j
  rfl

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.profile_map_jacobian_at_origin
