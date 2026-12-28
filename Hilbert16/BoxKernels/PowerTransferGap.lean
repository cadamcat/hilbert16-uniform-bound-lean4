import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.MismatchHit
import Hilbert16.BoxKernels.PowerHit
import Hilbert16.Challenge
/-!
# Clock-power transfer gap on the zero-mismatch set

A clock-power kernel reads the proposed endpoint logarithms and the proposed
left chart state. When the transverse mismatch vanishes, those proposed
endpoints are the flow endpoints, so the transfer equals the proposed right
chart state. The same identification holds throughout a neighborhood on which
the packed argument stays in the kernel domain.
Source: 10-terminal.tex:180–195,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter Set
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Clock-power argument packed from the proposed endpoints of a chart. -/
def endpointPowerArgument {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4) :
    Space (N.profiles.count + 4) :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (fun j => N.profiles.coefficient j p) (N.amplitude p))
    (Real.log (endpointChartClock (P := P) p leftEndpoint y)))
    (Real.log (endpointChartClock (P := P) p rightEndpoint y)))
    (endpointChartState (P := P) p leftEndpoint y)

/-- Vanishing mismatch identifies the proposed endpoints with the flow
endpoints, so the clock-power transfer equals the proposed right chart state. -/
theorem germ_power_zero_mismatch_transfer_eq_right
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hmiss : G.mismatch x = 0)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (harg : endpointPowerArgument N p x ∈ K.domain) :
    K.transfer (endpointPowerArgument N p x) =
      endpointChartState (P := P) p rightEndpoint x := by
  have hleft : G.flow x 0 = leftEndpoint x := G.initial x hx
  have hright : rightEndpoint x = G.flow x (G.time x) :=
    mismatch_zero_right_eq_hit G hx hmiss
  have harg' :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (fun j => N.profiles.coefficient j p) (N.amplitude p))
        (Real.log ((P.coordinate
          (Fin.append p (planeCoordinates (G.flow x 0)))).1)))
        (Real.log ((P.coordinate
          (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)))
        ((P.coordinate
          (Fin.append p (planeCoordinates (G.flow x 0)))).2) ∈ K.domain := by
    simpa [endpointPowerArgument, endpointChartClock, endpointChartState,
      ← hleft, hright] using harg
  have htransfer :=
    germ_power_transfer_eq_hit N p G hp hx hroom K hfield hinput harg'
  simpa [endpointPowerArgument, endpointChartClock, endpointChartState,
    hleft, ← hright] using htransfer

/-- On a neighborhood where the packed argument stays in the kernel domain
and the flow stays in the scalar region, every zero of the mismatch has
transfer equal to the proposed right chart state. -/
theorem germ_power_transfer_gap_vanish
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4}
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ K.domain) :
    ∀ᶠ y in 𝓝 x, G.mismatch y = 0 →
      K.transfer (endpointPowerArgument N p y) =
        endpointChartState (P := P) p rightEndpoint y := by
  filter_upwards [hnear] with y hy hmiss
  exact germ_power_zero_mismatch_transfer_eq_right N p G hp hy.1 hmiss hy.2.1
    K hfield hinput hy.2.2

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.germ_power_zero_mismatch_transfer_eq_right
#print axioms Hilbert16.BoxKernels.germ_power_transfer_gap_vanish
