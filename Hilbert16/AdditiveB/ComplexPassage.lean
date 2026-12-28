import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Holomorphic continuation of the actual residual additive passage

The actual residual passage is the endpoint value of the complex residual
equation `dz/dw = G(X, E, H, z)` along the endpoint path from the inner clock to
the outer endpoint, started at the input state. Along the path the slow
profiles stay in their box, the fast profiles have bounded sup and integral
against `|dw|` in terms of their amplitudes, and `G(X, 0, 0, z) = 0`; so for
small amplitudes the solution stays in a fixed fraction of the state room, and
analytic dependence of the Volterra solution makes the endpoint value one
holomorphic function of the clocks and bounded arguments. At real arguments the
path is the real segment from `q` to `p` and the value is the real transfer.

Source: `06-additive.tex:62–107,129–163`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (inverseAction additiveAClockRoom)

/-- The continued residual passage for the certificates whose inputs fit the
fraction `c` of the common rooms (the amplitude also below that fraction of the
lateral aperture) and whose threshold is at least `θ`: on a domain with a lower
threshold and doubled bounded box, a holomorphic function of the clocks and
bounded arguments which is the endpoint value of the complex residual equation
along the endpoint path of margin `margin`, from the input state; the solution
stays in half the state room of the model; it agrees with the real transfer of
every such kernel, whose outer endpoint is the inverse action.
Source: `06-additive.tex:62–107,129–163`. -/
structure AdditiveBComplexPassage {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) (c θ : ℝ) where
  threshold : ℝ
  threshold_large : max 1 T.geometry.threshold < threshold
  threshold_lt : threshold < θ
  margin : ℝ
  margin_positive : 0 < margin
  slope : ℝ
  slope_large : 2 * margin + 1 ≤ slope
  angle : ℝ
  angle_positive : 0 < angle
  angle_small : angle ≤ T.geometry.tilt / 64
  output : ℂ → ℂ → AdditiveBBoundedPoint S → ℂ
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × AdditiveBBoundedPoint S => output p.1 p.2.1 p.2.2)
    (additiveBPassageDomain S threshold slope angle
      (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius))
  trajectory : ℂ × ℂ × AdditiveBBoundedPoint S → ℝ → ℂ
  trajectory_start : ∀ p ∈ additiveBPassageDomain S threshold slope angle
      (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius),
    trajectory p 0 = p.2.2.2.2.2.2.1
  trajectory_end : ∀ p ∈ additiveBPassageDomain S threshold slope angle
      (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius),
    trajectory p 1 = output p.1 p.2.1 p.2.2
  trajectory_room : ∀ p ∈ additiveBPassageDomain S threshold slope angle
      (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius),
    ∀ τ ∈ Icc (0 : ℝ) 1, ‖trajectory p τ - (S.stateCenter : ℂ)‖ < S.stateRadius / 2
  trajectory_equation : ∀ p ∈ additiveBPassageDomain S threshold slope angle
      (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius),
    ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (trajectory p)
      (additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ *
        passageEquation S p.1 p.2.1 p.2.2 (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ)
          (trajectory p τ)) (Icc 0 1) τ
  real_domain : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
    C.amplitude ≤ c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt →
    C.inputRadius ≤ c * P.ordinaryRadius → C.parameterSlack ≤ c * P.ordinaryRadius →
    ∀ x ∈ K.domain, additiveBRealPoint C x ∈
      additiveBLateralDomain S threshold slope angle
        (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius) true ∩
      additiveBLateralDomain S threshold slope angle
        (2 * c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius) false
  real_endpoint : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
    C.amplitude ≤ c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt →
    C.inputRadius ≤ c * P.ordinaryRadius → C.parameterSlack ≤ c * P.ordinaryRadius →
    ∀ x ∈ K.domain,
      inverseAction (((C.layout x).1 : ℂ), ((C.layout x).2.2.1 : ℂ), ((C.layout x).2.1 : ℂ)) =
        (C.outerEndpoint x : ℂ)
  real_identity : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
    C.amplitude ≤ c * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt →
    C.inputRadius ≤ c * P.ordinaryRadius → C.parameterSlack ≤ c * P.ordinaryRadius →
    ∀ x ∈ K.domain,
      (K.transfer x : ℂ) = output (additiveBRealPoint C x).1 (additiveBRealPoint C x).2.1
        (additiveBRealPoint C x).2.2

end Hilbert16.AdditiveB
