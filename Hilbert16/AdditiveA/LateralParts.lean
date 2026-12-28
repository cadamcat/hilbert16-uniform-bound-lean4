import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Parts of the lateral linearization of the damped additive equation

The lateral linearization consists of four independent parts on one fixed
lateral geometry and one fixed choice of profile, parameter and state rooms:
the profile and field rooms, the nonlinear graph with zero data at the
decaying vertex, the convergent fiber change with zero data at the opposite
vertex, and the inverse of the fiber change on a smaller state disk.
Each part is stated with exactly the fields it supplies, and the parts are
assembled without further choices.
Source: `06-additive.tex:191–245,285–294,351–364`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fixed shape constants of the two lateral polygons. They depend on
nothing; only the threshold of the geometry is left free.
Source: `06-additive.tex:193–213`. -/
def StandardGeometry (G : AdditiveLateralGeometry) : Prop :=
  G.factor = 9 ∧ G.slope = 3 ∧ G.tilt = 1 / 16 ∧ G.obstacle = 1 / 128 ∧
    G.vertexRadius = 1 / 16 ∧ G.padding = 1 / 128

/-- A fixed bound for the growth of all lateral slow profiles on the
standard extended polygons, relative to their independent amplitudes. On
those polygons `|w| < 37 R` and `|w| > q / 256`, while the inner clock has
modulus below `2 q`; hence each profile is at most `512 ^ |r|` times its
amplitude. Source: `06-additive.tex:43–49,206–213`. -/
def lateralProfileGrowth (S : SlowProfileList) : ℝ :=
  ∑ i : Fin (S.count + 1), Real.rpow 512 |(additiveSlowWeight S i : ℝ)|

theorem one_le_lateralProfileGrowth (S : SlowProfileList) : 1 ≤ lateralProfileGrowth S := by
  unfold lateralProfileGrowth
  have hterm : ∀ i : Fin (S.count + 1), 1 ≤ Real.rpow 512 |(additiveSlowWeight S i : ℝ)| :=
    fun i => Real.one_le_rpow (by norm_num) (abs_nonneg _)
  calc (1 : ℝ) ≤ Real.rpow 512 |(additiveSlowWeight S (Fin.last S.count) : ℝ)| :=
        hterm (Fin.last S.count)
    _ ≤ ∑ i : Fin (S.count + 1), Real.rpow 512 |(additiveSlowWeight S i : ℝ)| :=
        Finset.single_le_sum (f := fun i => Real.rpow 512 |(additiveSlowWeight S i : ℝ)|)
          (fun i _ => zero_le_one.trans (hterm i)) (Finset.mem_univ _)

/-- The actual nonlinear graph on the lateral parameter domain, with zero
data at the decaying vertex. Source: `06-additive.tex:230–234,351–356`. -/
structure LateralGraph (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) where
  graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ
  graph_analytic : ∀ upper q R, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (graph upper q R)
      (additiveAParameterDomain G S profileRadius parameterRadius upper q R)
  graph_small : ∀ upper q R x, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖graph upper q R x‖ ≤ stateRadius / 16
  graph_equation : ∀ upper q R x, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    HasDerivAt (fun w => graph upper q R (x.1, w, x.2.2))
      (additiveAEquation G S upper q R x (graph upper q R x)) x.2.1
  graph_boundary : ∀ upper q R z a, G.threshold < q → 4 * q < R →
    z ∈ G.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
    graph upper q R (z, (if S.sign = -1 then -(G.factor * R : ℝ) else
      G.factor * R : ℝ), a) = 0

/-- The convergent regular fiber change around a given graph, with zero
fiber data at the opposite vertex and the exact linearized equation.
Source: `06-additive.tex:236–245,356–364`. -/
structure LateralFiber (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ)
    (graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ) where
  transform : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ
  coefficient : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℕ → ℂ
  transform_analytic : ∀ upper q R, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveLateralPoint S × ℂ => transform upper q R y.1 y.2)
      {y | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R ∧
        ‖y.2‖ < stateRadius}
  coefficient_analytic : ∀ upper q R m, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun x => coefficient upper q R x m)
      (additiveAParameterDomain G S profileRadius parameterRadius upper q R)
  zero_coefficient : ∀ upper q R x, coefficient upper q R x 0 = graph upper q R x
  linear_coefficient : ∀ upper q R x, coefficient upper q R x 1 = 1
  taylor_coefficient : ∀ upper q R x m, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    coefficient upper q R x m = ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[m])
      (transform upper q R x) 0 / (m.factorial : ℂ)
  converges : ∀ upper q R x u, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖u‖ < stateRadius → HasSum (fun m => coefficient upper q R x m * u ^ m)
      (transform upper q R x u)
  majorant : ℕ → ℝ
  majorant_nonnegative : ∀ m, 0 ≤ majorant m
  majorizes : ∀ upper q R x m, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    2 ≤ m → ‖coefficient upper q R x m‖ ≤ majorant m
  majorant_summable : Summable (fun m => majorant (m + 2) * stateRadius ^ (m + 2))
  majorant_small : (∑' m, majorant (m + 2) * stateRadius ^ (m + 2)) ≤ stateRadius / 4
  regular : ∀ upper q R x u, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖u‖ < stateRadius → ‖deriv (transform upper q R x) u - 1‖ ≤ 1 / 4
  fiber_boundary : ∀ upper q R z a m, G.threshold < q → 4 * q < R →
    z ∈ G.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
    2 ≤ m → coefficient upper q R
      (z, (if S.sign = -1 then G.factor * R else -(G.factor * R) : ℝ), a) m = 0
  linearization : ∀ upper q R x u, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖u‖ < stateRadius →
    deriv (fun w => transform upper q R (x.1, w, x.2.2) u) x.2.1 +
      additiveALinearSlope G S upper q R x (graph upper q R x) * u *
        deriv (transform upper q R x) u =
      additiveAEquation G S upper q R x (transform upper q R x u)

/-- The analytic inverse of a fiber change on the smaller state disk.
Source: `06-additive.tex:362–364`. -/
structure LateralInverse (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ)
    (transform : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ) where
  inverse : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ
  inverse_analytic : ∀ upper q R, G.threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (fun y : AdditiveLateralPoint S × ℂ => inverse upper q R y.1 y.2)
      {y | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R ∧
        ‖y.2‖ < stateRadius / 8}
  inverse_room : ∀ upper q R x v, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖v‖ < stateRadius / 8 → ‖inverse upper q R x v‖ < stateRadius / 2
  inverse_right : ∀ upper q R x v, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖v‖ < stateRadius / 8 → transform upper q R x (inverse upper q R x v) = v

/-- The lateral profiles stay in the field's profile box and in the
quarter disk on the whole lateral parameter domain. -/
def LateralProfileRoom (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius : ℝ) : Prop :=
  ∀ upper q R x, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖lateralSlowProfiles G S.slow upper q R x‖ < min S.profileRadius (1 / 4)

/-- The original field is defined at every lateral argument with a state in
the field's state disk. -/
def LateralFieldRoom (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius : ℝ) : Prop :=
  ∀ upper q R x v, G.threshold < q → 4 * q < R →
    x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R →
    ‖v‖ < S.stateRadius → additiveAArguments G S upper q R x v ∈ S.field.domain

/-- Assemble the four parts into the lateral linearization record; no
further choice is made. -/
def lateralLinearizationOfParts (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ)
    (hprofile_positive : 0 < profileRadius)
    (hprofile_small : profileRadius < min S.profileRadius (1 / 4))
    (hparameter_positive : 0 < parameterRadius)
    (hparameter_small : parameterRadius < S.parameterRadius)
    (hstate_positive : 0 < stateRadius) (hstate_small : stateRadius < S.stateRadius / 4)
    (hroom : LateralProfileRoom S G profileRadius parameterRadius)
    (hfield : LateralFieldRoom S G profileRadius parameterRadius)
    (Γ : LateralGraph S G profileRadius parameterRadius stateRadius)
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius Γ.graph)
    (Ψ : LateralInverse S G profileRadius parameterRadius stateRadius Φ.transform) :
    AdditiveALateralLinearization S where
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
  graph := Γ.graph
  transform := Φ.transform
  coefficient := Φ.coefficient
  inverse := Ψ.inverse
  profile_room := hroom
  field_room := hfield
  graph_analytic := Γ.graph_analytic
  graph_small := Γ.graph_small
  graph_equation := Γ.graph_equation
  graph_boundary := Γ.graph_boundary
  transform_analytic := Φ.transform_analytic
  coefficient_analytic := Φ.coefficient_analytic
  zero_coefficient := Φ.zero_coefficient
  linear_coefficient := Φ.linear_coefficient
  taylor_coefficient := Φ.taylor_coefficient
  converges := Φ.converges
  majorant := Φ.majorant
  majorant_nonnegative := Φ.majorant_nonnegative
  majorizes := Φ.majorizes
  majorant_summable := Φ.majorant_summable
  majorant_small := Φ.majorant_small
  regular := Φ.regular
  fiber_boundary := Φ.fiber_boundary
  linearization := Φ.linearization
  inverse_analytic := Ψ.inverse_analytic
  inverse_room := Ψ.inverse_room
  inverse_right := Ψ.inverse_right

end Hilbert16.AdditiveA
