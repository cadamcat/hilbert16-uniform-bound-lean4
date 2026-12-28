import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Parts of the fixed-side residual transformation

The residual transformation consists of three parts on one fixed lateral
geometry and one fixed choice of profile, parameter, state and fast rooms:
the profile room; the actual coefficient system (imbalanced transformation
coefficients with zero data at their decaying vertices and the balanced
drift, defined by the finite triangular recursion in total fast degree);
and the estimates (fixed-side majorants, the fixed-side tails, small pure
sides and the field room). Each part is stated with exactly the fields it
supplies, and the parts are assembled without further choices.
Source: `06-additive.tex:247–281,365–415`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The lateral profiles stay in the field's profile box and in the
quarter disk on the whole residual parameter domain.
Source: `06-additive.tex:206–213`. -/
def ResidualProfileRoom (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) : Prop :=
  ∀ upper q R x, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖lateralSlowProfiles G S.slow upper q R x.1‖ < min S.profileRadius (1 / 4)

/-- The actual residual coefficient system: imbalanced transformation
coefficients solving their diagonal equations with zero data at the decaying
vertex, and the balanced drift given by the balanced part of the composed
field. Source: `06-additive.tex:247–281`. -/
structure ResidualCoefficients (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) where
  transformCoefficient : Bool → ℝ → ℝ → AdditiveResidualCoefficients S
  driftCoefficient : Bool → ℝ → ℝ → AdditiveResidualCoefficients S
  transform_analytic : ∀ upper q R μ, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (transformCoefficient upper q R μ)
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
  drift_analytic : ∀ upper q R μ, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (driftCoefficient upper q R μ)
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
  transform_balanced : ∀ upper q R μ x, additiveImbalance S μ = 0 →
    transformCoefficient upper q R μ x = 0
  drift_support : ∀ upper q R μ x,
    additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 → driftCoefficient upper q R μ x = 0
  drift_equation : ∀ upper q R μ x, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    driftCoefficient upper q R μ x = if additiveImbalance S μ = 0 then
      additiveBCompositionCoefficient G S upper q R (transformCoefficient upper q R) μ x else 0
  transform_equation : ∀ upper q R μ x, G.threshold < q → 4 * q < R →
    additiveImbalance S μ ≠ 0 →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    HasDerivAt (fun w => transformCoefficient upper q R μ ((x.1.1, w, x.1.2.2), x.2))
      (additiveBCompositionCoefficient G S upper q R (transformCoefficient upper q R) μ x -
        additiveBDriftProduct S (transformCoefficient upper q R) (driftCoefficient upper q R) μ x -
        ((additiveImbalance S μ : ℂ) *
          (1 + lateralSlowProfiles G S.slow upper q R x.1 (Fin.last S.slow.count)) +
          (additiveFastPower S μ : ℂ) / x.1.2.1) * transformCoefficient upper q R μ x) x.1.2.1
  boundary : ∀ upper q R μ z a u, G.threshold < q → 4 * q < R →
    additiveImbalance S μ ≠ 0 → z ∈ G.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
    ‖u - (S.stateCenter : ℂ)‖ < stateRadius →
    transformCoefficient upper q R μ
      ((z, (if 0 < additiveImbalance S μ then -(G.factor * R) else G.factor * R : ℝ), a), u) = 0

/-- Fixed-side majorants of the actual coefficients on the doubled state
disk, uniform in the lateral side, the clocks and the anchor, with small
pure-side sums. A row fixes the left multi-index, a column the right one;
no joint convergence in both fast directions is asserted.
Source: `06-additive.tex:357–415`. -/
structure ResidualMajorants (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (t c : Bool → ℝ → ℝ → AdditiveResidualCoefficients S) where
  majorant : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ
  majorant_nonnegative : ∀ m n, 0 ≤ majorant m n
  majorizes : ∀ upper q R m n x, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R →
    ‖t upper q R (Fin.append m n) x‖ + ‖c upper q R (Fin.append m n) x‖ ≤ majorant m n
  rows_summable : ∀ m, Summable (fun n => fastRadius ^ (∑ i, n i) * majorant m n)
  columns_summable : ∀ n, Summable (fun m => fastRadius ^ (∑ i, m i) * majorant m n)
  left_pure_small : (∑' m, fastRadius ^ (∑ i, m i) * majorant m 0) ≤ stateRadius / 8
  right_pure_small : (∑' n, fastRadius ^ (∑ i, n i) * majorant 0 n) ≤ stateRadius / 8

/-- The fixed-left tail `∑ₙ c_{mn}(x) Hⁿ` of the transformation (`kind = true`)
or drift (`kind = false`) coefficients. -/
def residualLeftTail {S : AdditiveBSpec} (t c : Bool → ℝ → ℝ → AdditiveResidualCoefficients S)
    (kind : Bool) (m : Fin S.left.count → ℕ) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (H : ComplexSpace S.right.count) : ℂ :=
  ∑' n, (if kind then t upper q R (Fin.append m n) x else c upper q R (Fin.append m n) x) *
    fastMonomial H n

/-- The fixed-right tail `∑ₘ c_{mn}(x) Eᵐ`. -/
def residualRightTail {S : AdditiveBSpec} (t c : Bool → ℝ → ℝ → AdditiveResidualCoefficients S)
    (kind : Bool) (n : Fin S.right.count → ℕ) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (E : ComplexSpace S.left.count) : ℂ :=
  ∑' m, (if kind then t upper q R (Fin.append m n) x else c upper q R (Fin.append m n) x) *
    fastMonomial E m

/-- The estimates part: exactly the remaining fields of the residual
transformation for given coefficient functions.
Source: `06-additive.tex:285–294,357–415`. -/
structure ResidualEstimates (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (t c : Bool → ℝ → ℝ → AdditiveResidualCoefficients S) where
  majorant : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ
  majorant_nonnegative : ∀ m n, 0 ≤ majorant m n
  majorizes : ∀ upper q R m n x, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖t upper q R (Fin.append m n) x‖ + ‖c upper q R (Fin.append m n) x‖ ≤ majorant m n
  rows_summable : ∀ m, Summable (fun n => fastRadius ^ (∑ i, n i) * majorant m n)
  columns_summable : ∀ n, Summable (fun m => fastRadius ^ (∑ i, m i) * majorant m n)
  leftTail : Bool → (Fin S.left.count → ℕ) → Bool → ℝ → ℝ → AdditiveBPoint S →
    ComplexSpace S.right.count → ℂ
  rightTail : Bool → (Fin S.right.count → ℕ) → Bool → ℝ → ℝ → AdditiveBPoint S →
    ComplexSpace S.left.count → ℂ
  left_tail_sum : ∀ kind m upper q R x H, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖H‖ < fastRadius → HasSum (fun n =>
      (if kind then t upper q R (Fin.append m n) x else
        c upper q R (Fin.append m n) x) * fastMonomial H n)
      (leftTail kind m upper q R x H)
  right_tail_sum : ∀ kind n upper q R x E, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖E‖ < fastRadius → HasSum (fun m =>
      (if kind then t upper q R (Fin.append m n) x else
        c upper q R (Fin.append m n) x) * fastMonomial E m)
      (rightTail kind n upper q R x E)
  left_tail_analytic : ∀ kind m upper q R, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveBPoint S × ComplexSpace S.right.count =>
      leftTail kind m upper q R y.1 y.2)
      {y | y.1 ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R ∧
        ‖y.2‖ < fastRadius}
  right_tail_analytic : ∀ kind n upper q R, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveBPoint S × ComplexSpace S.left.count =>
      rightTail kind n upper q R y.1 y.2)
      {y | y.1 ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R ∧
        ‖y.2‖ < fastRadius}
  pure_left_small : ∀ upper q R x E, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖E‖ < fastRadius → ‖rightTail true 0 upper q R x E‖ ≤ stateRadius / 8 ∧
      ‖deriv (fun u => rightTail true 0 upper q R (x.1, u) E) x.2‖ ≤ 1 / 8
  pure_right_small : ∀ upper q R x H, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖H‖ < fastRadius → ‖leftTail true 0 upper q R x H‖ ≤ stateRadius / 8 ∧
      ‖deriv (fun u => leftTail true 0 upper q R (x.1, u) H) x.2‖ ≤ 1 / 8
  field_room : ∀ upper q R x E H, G.threshold < q → 4 * q < R →
    x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
    ‖E‖ < fastRadius → ‖H‖ < fastRadius →
    let v := x.2 + rightTail true 0 upper q R x E + leftTail true 0 upper q R x H
    ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius ∧
      Fin.append (Fin.append (Fin.append (Fin.append
        (fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i)) E) H)
          (fun _ : Fin 1 => v))
        (fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) ∈ S.field.domain

/-- Restrict a coefficient system to a smaller state disk. The coefficient
functions are unchanged. -/
def ResidualCoefficients.restrict {S : AdditiveBSpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ}
    (C : ResidualCoefficients S G profileRadius parameterRadius stateRadius)
    {stateRadius' : ℝ} (h : stateRadius' ≤ stateRadius) :
    ResidualCoefficients S G profileRadius parameterRadius stateRadius' where
  transformCoefficient := C.transformCoefficient
  driftCoefficient := C.driftCoefficient
  transform_analytic := fun upper q R μ hq hR x hx =>
    C.transform_analytic upper q R μ hq hR x ⟨hx.1, hx.2.1, hx.2.2.1, lt_of_lt_of_le hx.2.2.2 h⟩
  drift_analytic := fun upper q R μ hq hR x hx =>
    C.drift_analytic upper q R μ hq hR x ⟨hx.1, hx.2.1, hx.2.2.1, lt_of_lt_of_le hx.2.2.2 h⟩
  transform_balanced := C.transform_balanced
  drift_support := C.drift_support
  drift_equation := fun upper q R μ x hq hR hx =>
    C.drift_equation upper q R μ x hq hR ⟨hx.1, hx.2.1, hx.2.2.1, lt_of_lt_of_le hx.2.2.2 h⟩
  transform_equation := fun upper q R μ x hq hR hμ hx =>
    C.transform_equation upper q R μ x hq hR hμ ⟨hx.1, hx.2.1, hx.2.2.1, lt_of_lt_of_le hx.2.2.2 h⟩
  boundary := fun upper q R μ z a u hq hR hμ hz ha hu =>
    C.boundary upper q R μ z a u hq hR hμ hz ha (lt_of_lt_of_le hu h)

/-- Assemble the parts into the residual transformation record; no further
choice is made. -/
def residualTransformationOfParts (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (hprofile_positive : 0 < profileRadius)
    (hprofile_small : profileRadius < min S.profileRadius (1 / 4))
    (hparameter_positive : 0 < parameterRadius)
    (hparameter_small : parameterRadius < S.parameterRadius)
    (hstate_positive : 0 < stateRadius) (hstate_small : stateRadius < S.stateRadius / 8)
    (hfast_positive : 0 < fastRadius) (hfast_small : fastRadius < S.profileRadius / 4)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (C : ResidualCoefficients S G profileRadius parameterRadius stateRadius)
    (E : ResidualEstimates S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient) :
    AdditiveBResidualTransformation S where
  geometry := G
  profileRadius := profileRadius
  profileRadius_positive := hprofile_positive
  profileRadius_small := hprofile_small
  parameterRadius := parameterRadius
  parameterRadius_positive := hparameter_positive
  parameterRadius_small := hparameter_small
  stateRadius := stateRadius
  stateRadius_positive := hstate_positive
  stateRadius_small := hstate_small
  fastRadius := fastRadius
  fastRadius_positive := hfast_positive
  fastRadius_small := hfast_small
  transformCoefficient := C.transformCoefficient
  driftCoefficient := C.driftCoefficient
  transform_analytic := C.transform_analytic
  drift_analytic := C.drift_analytic
  profile_room := hroom
  transform_balanced := C.transform_balanced
  drift_support := C.drift_support
  drift_equation := C.drift_equation
  transform_equation := C.transform_equation
  boundary := C.boundary
  majorant := E.majorant
  majorant_nonnegative := E.majorant_nonnegative
  majorizes := E.majorizes
  rows_summable := E.rows_summable
  columns_summable := E.columns_summable
  leftTail := E.leftTail
  rightTail := E.rightTail
  left_tail_sum := E.left_tail_sum
  right_tail_sum := E.right_tail_sum
  left_tail_analytic := E.left_tail_analytic
  right_tail_analytic := E.right_tail_analytic
  pure_left_small := E.pure_left_small
  pure_right_small := E.pure_right_small
  field_room := E.field_room

end Hilbert16.AdditiveB
