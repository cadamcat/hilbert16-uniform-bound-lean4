import Mathlib.Algebra.MvPolynomial.PDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.ContinuousVariation
/-!
# The polynomial Jacobian and divergence

The coordinate trace of the analytic derivative equals the algebraic divergence obtained by
partial differentiation of the two defining polynomials.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Hilbert16.Flows

/-- Varying one polynomial coordinate has derivative given by the corresponding algebraic
partial derivative. -/
theorem hasDerivAt_eval_update (p : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (Function.update x i s) p)
      (MvPolynomial.eval (Function.update x i t) (MvPolynomial.pderiv i p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    convert hp.add hq using 1 <;> simp <;> (ext s; rfl)
  | mul_X p j hp =>
    by_cases hji : j = i
    · subst j
      convert hp.mul (hasDerivAt_id t) using 1 <;>
        simp [mul_comm, add_comm] <;> (ext s; rfl)
    · convert hp.mul (hasDerivAt_const t (x j)) using 1 <;>
        simp [hji, mul_comm] <;> (ext s; rfl)

/-- The trace of the field derivative agrees with its polynomial divergence. -/
theorem jacobian_trace_eq_divergence (V : PolynomialVectorField) (z : Plane) :
    (fderiv ℝ V.toFun z (1, 0)).1 + (fderiv ℝ V.toFun z (0, 1)).2 = divergence V z := by
  have hcoords₀ (s : ℝ) :
      planeCoordinates (s, z.2) = Function.update (planeCoordinates z) 0 s := by
    funext i
    by_cases hi : i = 0
    · simp [planeCoordinates, hi]
    · simp [planeCoordinates, hi]
  have hcoords₁ (s : ℝ) :
      planeCoordinates (z.1, s) = Function.update (planeCoordinates z) 1 s := by
    funext i
    by_cases hi : i = 0
    · simp [planeCoordinates, hi]
    · have hi₁ : i = 1 := by omega
      simp [planeCoordinates, hi₁]
  have hbase₀ : Function.update (planeCoordinates z) 0 z.1 = planeCoordinates z := by
    rw [← hcoords₀ z.1]
  have hbase₁ : Function.update (planeCoordinates z) 1 z.2 = planeCoordinates z := by
    rw [← hcoords₁ z.2]
  have hp : HasDerivAt (fun s => (V.toFun (s, z.2)).1)
      (MvPolynomial.eval (planeCoordinates z) (MvPolynomial.pderiv 0 V.P)) z.1 := by
    have h := hasDerivAt_eval_update V.P (planeCoordinates z) 0 z.1
    rw [hbase₀] at h
    convert h using 1
    funext s
    change MvPolynomial.eval (planeCoordinates (s, z.2)) V.P =
      MvPolynomial.eval (Function.update (planeCoordinates z) 0 s) V.P
    rw [hcoords₀]
  have hq : HasDerivAt (fun s => (V.toFun (z.1, s)).2)
      (MvPolynomial.eval (planeCoordinates z) (MvPolynomial.pderiv 1 V.Q)) z.2 := by
    have h := hasDerivAt_eval_update V.Q (planeCoordinates z) 1 z.2
    rw [hbase₁] at h
    convert h using 1
    funext s
    change MvPolynomial.eval (planeCoordinates (z.1, s)) V.Q =
      MvPolynomial.eval (Function.update (planeCoordinates z) 1 s) V.Q
    rw [hcoords₁]
  have hfield := (Hilbert16.Flows.PolynomialVectorField.analyticAt V z).differentiableAt.hasFDerivAt
  have hfield₁ : HasFDerivAt (fun x => (V.toFun x).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ V.toFun z)) z := hfield.fst
  have hfield₂ : HasFDerivAt (fun x => (V.toFun x).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ V.toFun z)) z := hfield.snd
  have hp' := hfield₁.comp_hasDerivAt_of_eq (x := z.1)
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)) (by rfl)
  have hq' := hfield₂.comp_hasDerivAt_of_eq (x := z.2)
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)) (by rfl)
  have hdiag₀ : (fderiv ℝ V.toFun z (1, 0)).1 =
      MvPolynomial.eval (planeCoordinates z) (MvPolynomial.pderiv 0 V.P) := hp'.unique hp
  have hdiag₁ : (fderiv ℝ V.toFun z (0, 1)).2 =
      MvPolynomial.eval (planeCoordinates z) (MvPolynomial.pderiv 1 V.Q) := hq'.unique hq
  rw [hdiag₀, hdiag₁]
  rfl

end Hilbert16.Rotation
