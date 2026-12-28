import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.BoxKernels.NozeroNormalized
import Hilbert16.Challenge
/-!
# Chart derivatives along an endpoint germ

On the time interval of an endpoint germ, the chart state of a zero-power
passage changes at the rate `clockVelocity / τ * amplitude * factor`, and
the logarithm of the chart clock changes at the rate `clockVelocity / τ`.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The chart state along an endpoint germ obeys the zero-power scalar
equation at every time in the germ interval. -/
theorem germ_zero_power_state_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (G.time x))
    (hroom : Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    HasDerivAt
      (fun s => (P.coordinate (Fin.append p (planeCoordinates (G.flow x s)))).2)
      (P.clockVelocity (Fin.append p (planeCoordinates (G.flow x t))) /
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).1 *
        N.amplitude p *
        N.factor.value p
          (N.profiles.value p
            (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).1 1)
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).2)
      t := by
  have hto : (A.field p).toFun (G.flow x t) = V.toFun (G.flow x t) :=
    congrArg (fun W => W.toFun (G.flow x t)) hp
  have hcurve := G.solution x hx t ht
  rw [← hto] at hcurve
  exact nozero_zero_power_state_hasDerivAt N hpow p hcurve hroom

/-- The logarithm of the chart clock along an endpoint germ has derivative
`clockVelocity / τ`. -/
theorem germ_clock_log_hasDerivAt (P : ScalarIdentityPiece A) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (G.time x))
    (hroom : Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    HasDerivAt
      (fun s => Real.log
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x s)))).1)
      (P.clockVelocity (Fin.append p (planeCoordinates (G.flow x t))) /
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).1)
      t := by
  have hto : (A.field p).toFun (G.flow x t) = V.toFun (G.flow x t) :=
    congrArg (fun W => W.toFun (G.flow x t)) hp
  have hcurve := G.solution x hx t ht
  rw [← hto] at hcurve
  exact chartClock_log_hasDerivAt P p hcurve hroom

#print axioms germ_zero_power_state_hasDerivAt
#print axioms germ_clock_log_hasDerivAt

end Hilbert16.BoxKernels
