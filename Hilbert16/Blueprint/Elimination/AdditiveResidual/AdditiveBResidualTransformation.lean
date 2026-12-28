import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBResidualTransformation`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Actual imbalanced coefficients and balanced drift. Common fast,
profile, state and parameter rooms precede every side index or charge budget.
Row and column majorants sum only the corresponding fixed-side tails.
Source: `06-additive.tex:247–281,365–415`. -/
structure AdditiveBResidualTransformation (S : AdditiveBSpec) where
  geometry : AdditiveLateralGeometry
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profileRadius_small : profileRadius < min S.profileRadius (1 / 4)
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameterRadius_small : parameterRadius < S.parameterRadius
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  stateRadius_small : stateRadius < S.stateRadius / 8
  fastRadius : ℝ
  fastRadius_positive : 0 < fastRadius
  fastRadius_small : fastRadius < S.profileRadius / 4
  transformCoefficient : Bool → ℝ → ℝ → AdditiveResidualCoefficients S
  driftCoefficient : Bool → ℝ → ℝ → AdditiveResidualCoefficients S
  transform_analytic : ∀ upper q R μ, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (transformCoefficient upper q R μ)
      (additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R)
  drift_analytic : ∀ upper q R μ, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (driftCoefficient upper q R μ)
      (additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R)
  profile_room : ∀ upper q R x, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖lateralSlowProfiles geometry S.slow upper q R x.1‖ < min S.profileRadius (1 / 4)
  transform_balanced : ∀ upper q R μ x, additiveImbalance S μ = 0 →
    transformCoefficient upper q R μ x = 0
  drift_support : ∀ upper q R μ x,
    additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 → driftCoefficient upper q R μ x = 0
  drift_equation : ∀ upper q R μ x, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    driftCoefficient upper q R μ x = if additiveImbalance S μ = 0 then
      additiveBCompositionCoefficient geometry S upper q R (transformCoefficient upper q R) μ x else 0
  transform_equation : ∀ upper q R μ x, geometry.threshold < q → 4 * q < R →
    additiveImbalance S μ ≠ 0 →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    HasDerivAt (fun w => transformCoefficient upper q R μ ((x.1.1, w, x.1.2.2), x.2))
      (additiveBCompositionCoefficient geometry S upper q R (transformCoefficient upper q R) μ x -
        additiveBDriftProduct S (transformCoefficient upper q R) (driftCoefficient upper q R) μ x -
        ((additiveImbalance S μ : ℂ) *
          (1 + lateralSlowProfiles geometry S.slow upper q R x.1 (Fin.last S.slow.count)) +
          (additiveFastPower S μ : ℂ) / x.1.2.1) * transformCoefficient upper q R μ x) x.1.2.1
  boundary : ∀ upper q R μ z a u, geometry.threshold < q → 4 * q < R →
    additiveImbalance S μ ≠ 0 → z ∈ geometry.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
    ‖u - (S.stateCenter : ℂ)‖ < stateRadius →
    transformCoefficient upper q R μ
      ((z, (if 0 < additiveImbalance S μ then -(geometry.factor * R) else geometry.factor * R : ℝ), a), u) = 0
  majorant : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ
  majorant_nonnegative : ∀ m n, 0 ≤ majorant m n
  majorizes : ∀ upper q R m n x, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖transformCoefficient upper q R (Fin.append m n) x‖ +
      ‖driftCoefficient upper q R (Fin.append m n) x‖ ≤ majorant m n
  rows_summable : ∀ m, Summable (fun n => fastRadius ^ (∑ i, n i) * majorant m n)
  columns_summable : ∀ n, Summable (fun m => fastRadius ^ (∑ i, m i) * majorant m n)
  leftTail : Bool → (Fin S.left.count → ℕ) → Bool → ℝ → ℝ → AdditiveBPoint S →
    ComplexSpace S.right.count → ℂ
  rightTail : Bool → (Fin S.right.count → ℕ) → Bool → ℝ → ℝ → AdditiveBPoint S →
    ComplexSpace S.left.count → ℂ
  left_tail_sum : ∀ kind m upper q R x H, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖H‖ < fastRadius → HasSum (fun n =>
      (if kind then transformCoefficient upper q R (Fin.append m n) x else
        driftCoefficient upper q R (Fin.append m n) x) * fastMonomial H n)
      (leftTail kind m upper q R x H)
  right_tail_sum : ∀ kind n upper q R x E, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖E‖ < fastRadius → HasSum (fun m =>
      (if kind then transformCoefficient upper q R (Fin.append m n) x else
        driftCoefficient upper q R (Fin.append m n) x) * fastMonomial E m)
      (rightTail kind n upper q R x E)
  left_tail_analytic : ∀ kind m upper q R, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveBPoint S × ComplexSpace S.right.count =>
      leftTail kind m upper q R y.1 y.2)
      {y | y.1 ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R ∧
        ‖y.2‖ < fastRadius}
  right_tail_analytic : ∀ kind n upper q R, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveBPoint S × ComplexSpace S.left.count =>
      rightTail kind n upper q R y.1 y.2)
      {y | y.1 ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R ∧
        ‖y.2‖ < fastRadius}
  pure_left_small : ∀ upper q R x E, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖E‖ < fastRadius → ‖rightTail true 0 upper q R x E‖ ≤ stateRadius / 8 ∧
      ‖deriv (fun u => rightTail true 0 upper q R (x.1, u) E) x.2‖ ≤ 1 / 8
  pure_right_small : ∀ upper q R x H, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖H‖ < fastRadius → ‖leftTail true 0 upper q R x H‖ ≤ stateRadius / 8 ∧
      ‖deriv (fun u => leftTail true 0 upper q R (x.1, u) H) x.2‖ ≤ 1 / 8
  field_room : ∀ upper q R x E H, geometry.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain geometry S profileRadius parameterRadius stateRadius upper q R →
    ‖E‖ < fastRadius → ‖H‖ < fastRadius →
    let v := x.2 + rightTail true 0 upper q R x E + leftTail true 0 upper q R x H
    ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius ∧
      Fin.append (Fin.append (Fin.append (Fin.append
        (fun i => lateralSlowProfiles geometry S.slow upper q R x.1 (Fin.castAdd 1 i)) E) H)
          (fun _ : Fin 1 => v))
        (fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) ∈ S.field.domain
