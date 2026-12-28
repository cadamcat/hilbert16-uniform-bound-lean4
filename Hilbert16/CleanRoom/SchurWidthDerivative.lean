import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.LinearCombination
/-! # The width derivative at fixed lower physical output -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter
open scoped Topology
open ContinuousLinearMap

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Differentiate the exact width identity along the curve with the
lower physical outputs held fixed. The amplitude is the signed
constant for a promotion and the new parameter for a thickness.
Source: `05-elimination.tex:354–370,917–927`. -/
theorem width_derivative_at_fixed_lower {amplitude width : ℝ → ℝ} {records : ℝ → G}
    {logWidth : ℝ × G × ℝ → ℝ} {u : ℝ}
    (amplitudeDiff : DifferentiableAt ℝ amplitude u)
    (widthDiff : DifferentiableAt ℝ width u) (recordDiff : DifferentiableAt ℝ records u)
    (logDiff : DifferentiableAt ℝ logWidth (width u, records u, u))
    (exactWidth : width =ᶠ[𝓝 u] fun v =>
      amplitude v * Real.exp (logWidth (width v, records v, v))) :
    let dlog := fderiv ℝ logWidth (width u, records u, u)
    deriv width u * (1 - width u * dlog (1, 0, 0)) =
      deriv amplitude u * Real.exp (logWidth (width u, records u, u)) +
        width u * dlog (0, deriv records u, 1) := by
  let dlog := fderiv ℝ logWidth (width u, records u, u)
  let scale := Real.exp (logWidth (width u, records u, u))
  let dwidth := deriv width u
  have along := widthDiff.hasDerivAt.prodMk (recordDiff.hasDerivAt.prodMk (hasDerivAt_id' u))
  have logAlong := logDiff.hasFDerivAt.comp_hasDerivAt_of_eq u along rfl
  have product := amplitudeDiff.hasDerivAt.mul logAlong.exp
  have total : dwidth = deriv amplitude u * scale +
      amplitude u * (scale * dlog (dwidth, deriv records u, 1)) :=
    (product.congr_of_eventuallyEq exactWidth).deriv
  have split : (dwidth, deriv records u, (1 : ℝ)) =
      dwidth • ((1, 0, 0) : ℝ × G × ℝ) + (0, deriv records u, 1) := by
    simp
  rw [split, map_add, map_smul] at total
  simp only [smul_eq_mul] at total
  have atPoint : width u = amplitude u * scale := exactWidth.eq_of_nhds
  change dwidth * (1 - width u * dlog (1, 0, 0)) =
    deriv amplitude u * scale + width u * dlog (0, deriv records u, 1)
  rw [atPoint]
  linear_combination total

/-- Eliminate the lower physical output from the completed width identity.
The tangent is determined by the lower Jacobian and its transverse column.
The components of the logarithmic derivative hold the other physical variables
and records fixed. Source: `05-elimination.tex:334–370,917–927`. -/
theorem completed_width_schur {Y : E × ℝ → E} {W : E × ℝ → ℝ} {R : E × ℝ → G}
    {amplitude : ℝ → ℝ} {logWidth : E × ℝ × G × ℝ → ℝ} {z : E × ℝ}
    (lowerDiff : DifferentiableAt ℝ Y z) (widthDiff : DifferentiableAt ℝ W z)
    (recordDiff : DifferentiableAt ℝ R z) (amplitudeDiff : DifferentiableAt ℝ amplitude z.2)
    (logDiff : DifferentiableAt ℝ logWidth (Y z, W z, R z, z.2))
    (lowerInverse : (fderiv ℝ Y z ∘L inl ℝ E ℝ).IsInvertible)
    (exactWidth : W =ᶠ[𝓝 z] fun x =>
      amplitude x.2 * Real.exp (logWidth (Y x, W x, R x, x.2))) :
    let lowerJacobian := fderiv ℝ Y z ∘L inl ℝ E ℝ
    let tangent : E × ℝ := (-lowerJacobian.inverse (fderiv ℝ Y z (0, 1)), 1)
    let S := fderiv ℝ W z tangent
    let K := fderiv ℝ R z tangent
    let L := fderiv ℝ logWidth (Y z, W z, R z, z.2)
    S * (1 - W z * L (0, 1, 0, 0)) =
      deriv amplitude z.2 * Real.exp (logWidth (Y z, W z, R z, z.2)) + W z * L (0, 0, K, 1) := by
  let lowerJacobian := fderiv ℝ Y z ∘L inl ℝ E ℝ
  let column := fderiv ℝ Y z (0, 1)
  let tangent : E × ℝ := (-lowerJacobian.inverse column, 1)
  let S := fderiv ℝ W z tangent
  let K := fderiv ℝ R z tangent
  let L := fderiv ℝ logWidth (Y z, W z, R z, z.2)
  let scale := Real.exp (logWidth (Y z, W z, R z, z.2))
  have last : tangent.2 = 1 := rfl
  have lowerFixed : fderiv ℝ Y z tangent = 0 := by
    have split : tangent = ((-lowerJacobian.inverse column, 0) : E × ℝ) + (0, 1) := by
      simp [tangent]
    rw [split, map_add]
    change lowerJacobian (-lowerJacobian.inverse column) + column = 0
    rw [map_neg, lowerInverse.self_apply_inverse, neg_add_cancel]
  have lastDerivative := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have logInputs := lowerDiff.hasFDerivAt.prodMk
    (widthDiff.hasFDerivAt.prodMk (recordDiff.hasFDerivAt.prodMk lastDerivative))
  have logAlong := logDiff.hasFDerivAt.comp z logInputs
  have ampAlong := amplitudeDiff.hasDerivAt.comp_hasFDerivAt z lastDerivative
  have derivative := ((ampAlong.mul logAlong.exp).congr_of_eventuallyEq exactWidth).fderiv
  have total := congrArg (fun D : (E × ℝ) →L[ℝ] ℝ => D tangent) derivative
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, prod_apply] at total
  change S = amplitude z.2 * (scale * L (fderiv ℝ Y z tangent, S, K, tangent.2)) +
    scale * (deriv amplitude z.2 * tangent.2) at total
  rw [lowerFixed, last, mul_one] at total
  have split : ((0, S, K, 1) : E × ℝ × G × ℝ) =
      S • ((0, 1, 0, 0) : E × ℝ × G × ℝ) + (0, 0, K, 1) := by simp
  rw [split, map_add, map_smul] at total
  simp only [smul_eq_mul] at total
  have atPoint : W z = amplitude z.2 * scale := exactWidth.eq_of_nhds
  change S * (1 - W z * L (0, 1, 0, 0)) = deriv amplitude z.2 * scale + W z * L (0, 0, K, 1)
  rw [atPoint]
  linear_combination total

#print axioms width_derivative_at_fixed_lower
#print axioms completed_width_schur

end Hilbert16.CleanRoom
