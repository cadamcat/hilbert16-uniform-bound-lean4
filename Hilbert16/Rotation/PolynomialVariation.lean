import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ContinuousVariation
import Hilbert16.Rotation.Jacobian
import Hilbert16.Rotation.Variational
/-!
# Rotation variation along polynomial trajectories

The polynomial divergence supplies the continuous trace coefficient. Nonconstant trajectories
have nonzero tangent, so the rotation parameter produces a positive transverse determinant.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set

/-- The parameter derivative of the constant-rotation family is its fixed quarter-turn field. -/
theorem hasDerivAt_rotate_parameter (V : PolynomialVectorField) (z : Plane) (μ : ℝ) :
    HasDerivAt (fun ν => (rotate V ν).toFun z) (quarterTurn (V.toFun z)) μ := by
  simpa [rotate_toFun, quarterTurn] using
    ((hasDerivAt_const μ (V.toFun z).1).sub
      ((hasDerivAt_id μ).mul_const (V.toFun z).2)).prodMk
      ((hasDerivAt_const μ (V.toFun z).2).add
        ((hasDerivAt_id μ).mul_const (V.toFun z).1))

/-- The cross product with the parameter derivative is independent of the rotation parameter. -/
theorem determinant_rotated_parameter (V : PolynomialVectorField) (z : Plane) (μ : ℝ) :
    determinant ((rotate V μ).toFun z) (quarterTurn (V.toFun z)) =
      (V.toFun z).1 ^ 2 + (V.toFun z).2 ^ 2 := by
  rw [rotate_toFun]
  simp [determinant, quarterTurn]
  ring

/-- Polynomial divergence is a continuous scalar function on the plane. -/
theorem continuous_divergence (V : PolynomialVectorField) : Continuous (divergence V) := by
  let W : PolynomialVectorField := ⟨MvPolynomial.pderiv 0 V.P, MvPolynomial.pderiv 1 V.Q⟩
  have hW : Continuous W.toFun :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff W).continuous
  change Continuous (fun z => (W.toFun z).1 + (W.toFun z).2)
  exact hW.fst.add hW.snd

/-- Uniqueness prevents a nonconstant polynomial trajectory from passing through an equilibrium. -/
theorem solution_field_ne_zero {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) (hnonconstant : ∃ s t : ℝ, z s ≠ z t) (t₀ : ℝ) :
    V.toFun (z t₀) ≠ 0 := by
  intro hzero
  have hconstant : IsSolution V (fun _ : ℝ => z t₀) := by
    intro s
    change HasDerivAt (fun _ : ℝ => z t₀) (V.toFun (z t₀)) s
    rw [hzero]
    exact hasDerivAt_const s (z t₀)
  have hsmooth : ContDiff ℝ 1 V.toFun :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).of_le (by norm_num)
  have heq : z = fun _ : ℝ => z t₀ :=
    Hilbert16.Flows.IsSolution.eq_of_eq hsmooth hz hconstant (t₀ := t₀) rfl
  obtain ⟨s, t, hst⟩ := hnonconstant
  apply hst
  calc
    z s = z t₀ := congrFun heq s
    _ = z t := (congrFun heq t).symm

/-- The tangent along a polynomial solution satisfies the homogeneous variational equation. -/
theorem hasDerivAt_solution_tangent {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) (t : ℝ) :
    HasDerivAt (fun s => V.toFun (z s))
      (fderiv ℝ V.toFun (z t) (V.toFun (z t))) t := by
  have hfield :=
    (Hilbert16.Flows.PolynomialVectorField.analyticAt V (z t)).differentiableAt.hasFDerivAt
  simpa only [Function.comp_def] using hfield.comp_hasDerivAt t (hz t)

/-- Along a nonconstant polynomial trajectory, a rotation parameter variation with zero initial
value has positive terminal determinant relative to the tangent. -/
theorem polynomial_rotation_variation_pos {V : PolynomialVectorField} {z u : ℝ → Plane}
    {T : ℝ} (hz : IsSolution V z) (hnonconstant : ∃ s t : ℝ, z s ≠ z t)
    (hT : 0 < T) (hu0 : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivAt u (fderiv ℝ V.toFun (z t) (u t) + quarterTurn (V.toFun (z t))) t) :
    0 < determinant (V.toFun (z T)) (u T) := by
  have hzcont : Continuous z := Hilbert16.Flows.IsSolution.continuous hz
  have htrace : Continuous (fun t =>
      (fderiv ℝ V.toFun (z t) (1, 0)).1 + (fderiv ℝ V.toFun (z t) (0, 1)).2) := by
    simpa only [jacobian_trace_eq_divergence, Function.comp_def] using
      (continuous_divergence V).comp hzcont
  exact rotation_variational_determinant_pos_of_continuous_trace
    (v := fun t => V.toFun (z t)) (A := fun t => fderiv ℝ V.toFun (z t))
    hT hu0 (fun t _ => hasDerivAt_solution_tangent hz t) hu htrace
    (fun t _ => solution_field_ne_zero hz hnonconstant t)

/-- The corrected rotation variation has nonzero coordinate on a return section. -/
theorem polynomial_return_variation_ne_zero {V : PolynomialVectorField} {z u : ℝ → Plane}
    {T : ℝ} {e : Plane} {τ c : ℝ}
    (hz : IsSolution V z) (hnonconstant : ∃ s t : ℝ, z s ≠ z t)
    (hT : 0 < T) (hu0 : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivAt u (fderiv ℝ V.toFun (z t) (u t) + quarterTurn (V.toFun (z t))) t)
    (hcorrection : c • e = u T + τ • V.toFun (z T)) : c ≠ 0 :=
  return_coordinate_variation_ne_zero
    (ne_of_gt (polynomial_rotation_variation_pos hz hnonconstant hT hu0 hu)) hcorrection

end Hilbert16.Rotation
