import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveALateralLinearization`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Actual nonlinear graph and convergent regular fiber change for one
bounded analytic additive field. All smallness/room choices precede every
state coefficient and derivative request.
Source: `06-additive.tex:230–245,285–294,351–364`. -/
structure AdditiveALateralLinearization (S : AdditiveASpec) where
  geometry : AdditiveLateralGeometry
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profileRadius_small : profileRadius < min S.profileRadius (1 / 4)
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameterRadius_small : parameterRadius < S.parameterRadius
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  stateRadius_small : stateRadius < S.stateRadius / 4
  graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ
  transform : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ
  coefficient : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℕ → ℂ
  inverse : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ
  profile_room : ∀ upper q R x, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖lateralSlowProfiles geometry S.slow upper q R x‖ < min S.profileRadius (1 / 4)
  field_room : ∀ upper q R x v, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖v‖ < S.stateRadius → additiveAArguments geometry S upper q R x v ∈ S.field.domain
  graph_analytic : ∀ upper q R, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (graph upper q R)
      (additiveAParameterDomain geometry S profileRadius parameterRadius upper q R)
  graph_small : ∀ upper q R x, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖graph upper q R x‖ ≤ stateRadius / 16
  graph_equation : ∀ upper q R x, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    HasDerivAt (fun w => graph upper q R (x.1, w, x.2.2))
      (additiveAEquation geometry S upper q R x (graph upper q R x)) x.2.1
  graph_boundary : ∀ upper q R z a, geometry.threshold < q → 4 * q < R →
    z ∈ geometry.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
    graph upper q R (z, (if S.sign = -1 then -(geometry.factor * R : ℝ) else
      geometry.factor * R : ℝ), a) = 0
  transform_analytic : ∀ upper q R, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveLateralPoint S × ℂ => transform upper q R y.1 y.2)
      {y | y.1 ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R ∧
        ‖y.2‖ < stateRadius}
  coefficient_analytic : ∀ upper q R m, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun x => coefficient upper q R x m)
      (additiveAParameterDomain geometry S profileRadius parameterRadius upper q R)
  zero_coefficient : ∀ upper q R x, coefficient upper q R x 0 = graph upper q R x
  linear_coefficient : ∀ upper q R x, coefficient upper q R x 1 = 1
  taylor_coefficient : ∀ upper q R x m, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    coefficient upper q R x m = ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[m])
      (transform upper q R x) 0 / (m.factorial : ℂ)
  converges : ∀ upper q R x u, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖u‖ < stateRadius → HasSum (fun m => coefficient upper q R x m * u ^ m)
      (transform upper q R x u)
  majorant : ℕ → ℝ
  majorant_nonnegative : ∀ m, 0 ≤ majorant m
  majorizes : ∀ upper q R x m, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    2 ≤ m → ‖coefficient upper q R x m‖ ≤ majorant m
  majorant_summable : Summable (fun m => majorant (m + 2) * stateRadius ^ (m + 2))
  majorant_small : (∑' m, majorant (m + 2) * stateRadius ^ (m + 2)) ≤ stateRadius / 4
  regular : ∀ upper q R x u, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖u‖ < stateRadius → ‖deriv (transform upper q R x) u - 1‖ ≤ 1 / 4
  fiber_boundary : ∀ upper q R z a m, geometry.threshold < q → 4 * q < R →
    z ∈ geometry.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
    2 ≤ m → coefficient upper q R
      (z, (if S.sign = -1 then geometry.factor * R else -(geometry.factor * R) : ℝ), a) m = 0
  linearization : ∀ upper q R x u, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖u‖ < stateRadius →
    deriv (fun w => transform upper q R (x.1, w, x.2.2) u) x.2.1 +
      additiveALinearSlope geometry S upper q R x (graph upper q R x) * u *
        deriv (transform upper q R x) u =
      additiveAEquation geometry S upper q R x (transform upper q R x u)
  inverse_analytic : ∀ upper q R, geometry.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveLateralPoint S × ℂ => inverse upper q R y.1 y.2)
      {y | y.1 ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R ∧
        ‖y.2‖ < stateRadius / 8}
  inverse_room : ∀ upper q R x v, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖v‖ < stateRadius / 8 → ‖inverse upper q R x v‖ < stateRadius / 2
  inverse_right : ∀ upper q R x v, geometry.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain geometry S profileRadius parameterRadius upper q R →
    ‖v‖ < stateRadius / 8 → transform upper q R x (inverse upper q R x v) = v
