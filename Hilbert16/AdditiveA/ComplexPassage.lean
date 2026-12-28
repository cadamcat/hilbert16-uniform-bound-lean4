import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Holomorphic continuation of the actual damped additive passage

The two clocks `q < Q` of the damped additive model and its bounded arguments
(logarithmic correction `δ`, slow amplitudes `χ`, input state `v`, ordinary
parameters `η`) are complexified. The outer endpoint `W` solves the complex
action equation `W + δ q log (W / q) = Q`. On each lateral determination the
actual passage is the exact conjugacy formula of the lateral linearization
`T`: the input state is linearized at the input endpoint, multiplied by the
exponential of the increment of a primitive of the linear slope, and
transformed back at the output endpoint. The homogeneous propagator has
modulus at most one along a path on which the real part of the action
increases, and the slow part of the slope has bounded integral, so the linear
coordinate stays in its disk; analytic dependence of the solution and ODE
uniqueness along the path make the formula one holomorphic function of the
clocks and bounded arguments that agrees with the real transfer.

Source: `06-additive.tex:129–170,1065–1072`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- Complex bounded arguments of the damped additive passage: logarithmic
correction, slow amplitudes, input state and ordinary parameters. -/
abbrev AdditiveABoundedPoint (S : AdditiveASpec) :=
  ℂ × ComplexSpace S.slow.count × ℂ × ComplexSpace S.ordinaryDimension

/-- The complex box of bounded arguments: correction, amplitudes and state
below `r`, parameters within `ρ` of the parameter center. -/
def additiveABoundedBox (S : AdditiveASpec) (r ρ : ℝ) : Set (AdditiveABoundedPoint S) :=
  {y | ‖y.1‖ < r ∧ ‖y.2.1‖ < r ∧ ‖y.2.2.1‖ < r ∧
    ‖y.2.2.2 - complexify S.parameterCenter‖ < ρ}

/-- The clock room of one lateral determination: the inner clock beyond the
threshold, the outer clock more than four times larger in modulus, the real
part of the charge exponent dominating the logarithm of the outer clock, and both
clocks in the half-plane of the determination enlarged by a fixed angle. No condition
on the relative angle of the clocks: the endpoint rotation stays inside the lateral
aperture because the correction is small against it (`06-additive.tex:143–146,193–205`). -/
def additiveAClockRoom (threshold slope angle : ℝ) (upper : Bool) : Set (ℂ × ℂ) :=
  {p | threshold < p.1.re ∧ 4 * ‖p.1‖ < ‖p.2‖ ∧ slope * Real.log ‖p.2‖ < (p.2 - p.1).re ∧
    -(angle * p.1.re) < (if upper then p.1.im else -p.1.im) ∧
    -(angle * p.2.re) < (if upper then p.2.im else -p.2.im)}

/-- The clock room with ratio margin: as `additiveAClockRoom`, with `3 ‖q‖ < ‖Q‖`
in place of `4 ‖q‖ < ‖Q‖`. Around every point of the clock room a disc of fixed
radius stays in this room, so holomorphic functions on it have Cauchy estimates
on the clock room. -/
def additiveWideClockRoom (threshold slope angle : ℝ) (upper : Bool) : Set (ℂ × ℂ) :=
  {p | threshold < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2‖ ∧ slope * Real.log ‖p.2‖ < (p.2 - p.1).re ∧
    -(angle * p.1.re) < (if upper then p.1.im else -p.1.im) ∧
    -(angle * p.2.re) < (if upper then p.2.im else -p.2.im)}

/-- The clock room lies in the wide clock room. -/
theorem additiveAClockRoom_subset_wide (threshold slope angle : ℝ) (upper : Bool) :
    additiveAClockRoom threshold slope angle upper ⊆
      additiveWideClockRoom threshold slope angle upper :=
  fun p hp => ⟨hp.1, by linarith [hp.2.1, norm_nonneg p.1], hp.2.2⟩

/-- The domain of the continued passage on one lateral determination: the
wide clock room, the bounded box, and a logarithmic correction of imaginary part
below `κ` (it rotates the outer endpoint against the inner clock). -/
def additiveALateralDomain (S : AdditiveASpec) (threshold slope angle κ r ρ : ℝ) (upper : Bool) :
    Set (ℂ × ℂ × AdditiveABoundedPoint S) :=
  {p | (p.1, p.2.1) ∈ additiveWideClockRoom threshold slope angle upper ∧
    p.2.2 ∈ additiveABoundedBox S r ρ ∧ |p.2.2.1.im| < κ}

/-- The domain of the continued passage: the union of both determinations. -/
def additiveAPassageDomain (S : AdditiveASpec) (threshold slope angle κ r ρ : ℝ) :
    Set (ℂ × ℂ × AdditiveABoundedPoint S) :=
  additiveALateralDomain S threshold slope angle κ r ρ true ∪
    additiveALateralDomain S threshold slope angle κ r ρ false

/-- The lateral profile parameters of complex arguments: a slow amplitude of
positive exponent `e` absorbs `Q^{-e}` (principal power), one of negative
exponent is itself; the logarithmic correction fills the clock-correction
slot; the ordinary parameters follow. -/
def passageParameters (S : AdditiveASpec) (Q δ : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append
    (fun j => χ j * if S.slow.exponent j < 0 then 1 else
      Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q))
    (fun _ : Fin 1 => δ)) η

/-- The input endpoint of the damped direction: the inner clock for the
damping sign `-1`, the outer endpoint otherwise. -/
def passageIn (S : AdditiveASpec) (q W : ℂ) : ℂ := if S.sign = -1 then q else W

/-- The output endpoint of the damped direction. -/
def passageOut (S : AdditiveASpec) (q W : ℂ) : ℂ := if S.sign = -1 then W else q

/-- The part of the parameter domain of one lateral construction over its
polygon (without the vertex disks). -/
def lateralPolygonDomain (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ) :
    Set (AdditiveLateralPoint S) :=
  {x | x.1 ∈ L.geometry.innerRoom upper q R ∧
    x.2.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q R upper ∧
    x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R}

/-- A primitive in the endpoint variable of the linear slope at the graph, over
the polygon of one lateral construction. -/
def IsSlopePrimitive (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (Λ : AdditiveLateralPoint S → ℂ) : Prop :=
  ∀ x ∈ lateralPolygonDomain L upper q R,
    HasDerivAt (fun w => Λ (x.1, w, x.2.2))
      (additiveALinearSlope L.geometry S upper q R x (L.graph upper q R x)) x.2.1

/-- The exact conjugacy formula of one lateral construction: linearize the
input state at the input endpoint, multiply by the exponential of the
increment of a slope primitive, transform back at the output endpoint.
Source: `06-additive.tex:1065–1072`. -/
def lateralPassage (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (Λ : AdditiveLateralPoint S → ℂ) (z W : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (v : ℂ) : ℂ :=
  L.transform upper q R (z, passageOut S z W, a)
    (Complex.exp (Λ (z, passageOut S z W, a) - Λ (z, passageIn S z W, a)) *
      L.inverse upper q R (z, passageIn S z W, a) v)

/-- The complexified clocks and bounded arguments of a real kernel argument. -/
def additiveARealPoint {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S)
    (x : Space a) : ℂ × ℂ × AdditiveABoundedPoint S :=
  ((C.layout x).1, (C.layout x).2.1, ((C.layout x).2.2.1, complexify (C.layout x).2.2.2.1,
    (C.layout x).2.2.2.2.1, complexify (C.layout x).2.2.2.2.2))

/-- The continued damped additive passage for the certificates whose inputs
fit the fraction `c` of the common rooms and whose threshold is at least `θ`:
one holomorphic function of the clocks and bounded arguments on a domain with
a lower threshold, the wide clock room and a doubled bounded box, bounded by half
the state radius, with a holomorphic outer endpoint;
it agrees with the real transfer of every such kernel, and on each lateral
determination it is the conjugacy formula of the lateral construction at the
frozen moduli `‖q‖` and `2 ‖Q‖`, for every slope primitive. The bounded box carries the
lateral aperture as a factor (`06-additive.tex:143–146,193–205`).
Source: `06-additive.tex:129–170,1065–1072`. -/
structure AdditiveAComplexPassage {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (c θ : ℝ) where
  threshold : ℝ
  threshold_large : max 1 L.geometry.threshold < threshold
  threshold_lt : threshold < θ
  slope : ℝ
  slope_positive : 0 < slope
  angle : ℝ
  angle_positive : 0 < angle
  deviation : ℝ
  deviation_positive : 0 < deviation
  output : ℂ → ℂ → AdditiveABoundedPoint S → ℂ
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S => output p.1 p.2.1 p.2.2)
    (additiveAPassageDomain S threshold slope angle deviation (2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt)
      (2 * c * P.parameterRadius))
  output_bound : ∀ p ∈ additiveAPassageDomain S threshold slope angle deviation
      (2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) (2 * c * P.parameterRadius),
    ‖output p.1 p.2.1 p.2.2‖ ≤ S.stateRadius / 2
  endpoint : ℂ → ℂ → ℂ → ℂ
  endpoint_analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => endpoint p.1 p.2.1 p.2.2)
    {p | (p.1, p.2.2) ∈ additiveWideClockRoom threshold slope angle true ∪
        additiveWideClockRoom threshold slope angle false ∧
      ‖p.2.1‖ < 2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ∧ |p.2.1.im| < deviation}
  endpoint_action : ∀ (q δ Q : ℂ), (q, Q) ∈ additiveWideClockRoom threshold slope angle true ∪
      additiveWideClockRoom threshold slope angle false →
    ‖δ‖ < 2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt → |δ.im| < deviation →
    endpoint q δ Q + δ * q * Complex.log (endpoint q δ Q / q) = Q
  real_domain : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
    C.amplitude ≤ c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
    C.parameterSlack ≤ c * P.parameterRadius → ∀ x ∈ K.domain,
      additiveARealPoint C x ∈ additiveALateralDomain S threshold slope angle deviation
        (2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) (2 * c * P.parameterRadius) true ∩
      additiveALateralDomain S threshold slope angle deviation
        (2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) (2 * c * P.parameterRadius) false
  real_endpoint : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
    C.amplitude ≤ c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
    C.parameterSlack ≤ c * P.parameterRadius → ∀ x ∈ K.domain,
      endpoint ((C.layout x).1 : ℂ) ((C.layout x).2.2.1 : ℂ) ((C.layout x).2.1 : ℂ) =
        (C.outerEndpoint x : ℂ)
  real_identity : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
    C.amplitude ≤ c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
    C.parameterSlack ≤ c * P.parameterRadius → ∀ x ∈ K.domain,
      (K.transfer x : ℂ) = output (additiveARealPoint C x).1 (additiveARealPoint C x).2.1
        (additiveARealPoint C x).2.2
  lateral : ∀ (upper : Bool) (p : ℂ × ℂ × AdditiveABoundedPoint S),
    p ∈ additiveALateralDomain S threshold slope angle deviation
      (2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) (2 * c * P.parameterRadius) upper →
    ∀ Λ : AdditiveLateralPoint S → ℂ, IsSlopePrimitive L upper ‖p.1‖ (2 * ‖p.2.1‖) Λ →
      output p.1 p.2.1 p.2.2 = lateralPassage L upper ‖p.1‖ (2 * ‖p.2.1‖) Λ p.1
        (endpoint p.1 p.2.2.1 p.2.1)
        (passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) p.2.2.2.2.1

end Hilbert16.AdditiveA
