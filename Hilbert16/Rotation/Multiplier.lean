import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.Jacobian
import Hilbert16.Rotation.PolynomialVariation
import Hilbert16.Rotation.Variational
/-!
# The transverse variational multiplier

The determinant of the tangent and a homogeneous state variation solves the scalar linear
ODE with coefficient equal to the divergence. Its value after a closed trajectory segment
therefore acquires the exponential of the divergence integral.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set

/-- The integrating-factor formula for a scalar homogeneous variation. -/
theorem linear_variation_eq_exp {a w : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (ha : Continuous a)
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (a t * w t) t) :
    w T = Real.exp (∫ t in (0 : ℝ)..T, a t) * w 0 := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s
  let f : ℝ → ℝ := fun t => Real.exp (-A t) * w t
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt f 0 t := by
    have hA : HasDerivAt A (a t) t := (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
    convert (hA.neg.exp).mul (hw t ht) using 1 <;> dsimp [f] <;> ring
  have hc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have heq := constant_of_has_deriv_right_zero hc
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) T ⟨hT.le, le_rfl⟩
  have heq' : Real.exp (-A T) * w T = w 0 := by simpa [f, A] using heq
  calc
    w T = (Real.exp (A T) * Real.exp (-A T)) * w T := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (A T) * w 0 := by rw [mul_assoc, heq']
    _ = _ := rfl

/-- Along a polynomial trajectory, a homogeneous state variation has the exponential divergence
as its transverse determinant multiplier. -/
theorem determinant_variational_multiplier {V : PolynomialVectorField} {z u : ℝ → Plane}
    {T : ℝ} (hz : IsSolution V z) (hT : 0 < T)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (fderiv ℝ V.toFun (z t) (u t)) t) :
    determinant (V.toFun (z T)) (u T) =
      Real.exp (∫ t in (0 : ℝ)..T, divergence V (z t)) *
        determinant (V.toFun (z 0)) (u 0) := by
  apply linear_variation_eq_exp (a := fun t => divergence V (z t))
    (w := fun t => determinant (V.toFun (z t)) (u t)) hT
    ((continuous_divergence V).comp (Hilbert16.Flows.IsSolution.continuous hz))
  intro t ht
  have h := hasDerivAt_determinant (hasDerivAt_solution_tangent hz t) (hu t ht)
  simpa only [determinant_linear_variation, jacobian_trace_eq_divergence] using h

/-- At a closed trajectory segment, the differentiated return-time relation identifies the
return-coordinate derivative with the transverse multiplier. -/
theorem return_derivative_eq_multiplier {V : PolynomialVectorField} {z u : ℝ → Plane}
    {T c τ : ℝ} {e : Plane} (hz : IsSolution V z) (hT : 0 < T)
    (hclosed : z T = z 0) (hu0 : u 0 = e)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (fderiv ℝ V.toFun (z t) (u t)) t)
    (he : determinant (V.toFun (z 0)) e ≠ 0)
    (hcorrection : c • e = u T + τ • V.toFun (z T)) :
    c = Real.exp (∫ t in (0 : ℝ)..T, divergence V (z t)) := by
  have hm := determinant_variational_multiplier hz hT hu
  rw [hclosed, hu0] at hm
  have hc : c * determinant (V.toFun (z 0)) e =
      determinant (V.toFun (z T)) (u T) := by
    have h := congrArg (determinant (V.toFun (z T))) hcorrection
    rw [determinant_return_time_correction, hclosed] at h
    rw [hclosed]
    calc
      c * determinant (V.toFun (z 0)) e = determinant (V.toFun (z 0)) (c • e) := by
        simp [determinant]; ring
      _ = _ := h
  rw [hclosed, hm] at hc
  exact mul_right_cancel₀ he hc

end Hilbert16.Rotation
