import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.BoxKernels.GermChartFactor
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerTransferGap
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
import Hilbert16.Challenge
/-!
# Analytic chart gap of a clock-power endpoint transfer

The proposed right chart state and the clock-power transfer of the packed
endpoint logarithms are analytic where both chart points lie in the scalar
region and the packed argument lies in the kernel domain. Their difference
vanishes on the zero-mismatch set, so it is an analytic multiple of the
transverse mismatch.
Source: 10-terminal.tex:180–195,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter Set
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Difference between the proposed right chart state and the clock-power
transfer. -/
def endpointPowerGap {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (K : ScalarKernel (N.profiles.count + 4)) (y : Space 4) : ℝ :=
  endpointChartState (P := P) p rightEndpoint y -
    K.transfer (endpointPowerArgument N p y)

/-- The packed clock-power argument depends analytically on the proposed
endpoint wherever both chart points lie in the scalar region. -/
theorem endpointPowerArgument_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) {x : Space 4}
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    AnalyticAt ℝ (endpointPowerArgument N p) x := by
  have hcoeff : AnalyticAt ℝ
      (fun _ : Space 4 =>
        (Fin.snoc (fun j => N.profiles.coefficient j p) (N.amplitude p) :
          Space (N.profiles.count + 1))) x :=
    analyticAt_const
  have hleftLog :=
    endpointChartLog_analytic p leftEndpoint (leftEndpoint_analytic x) hleft
  have hrightLog :=
    endpointChartLog_analytic p rightEndpoint (rightEndpoint_analytic x) hright
  have hstate :=
    endpointChartState_analytic p leftEndpoint (leftEndpoint_analytic x) hleft
  have hstart : AnalyticAt ℝ
      (fun y : Space 4 =>
        (Fin.snoc
          (Fin.snoc (fun j => N.profiles.coefficient j p) (N.amplitude p))
          (Real.log (endpointChartClock (P := P) p leftEndpoint y)) :
            Space (N.profiles.count + 2))) x := by
    have hraw :=
      (snocSpace_analytic (m := N.profiles.count + 1)
        ((Fin.snoc (fun j => N.profiles.coefficient j p) (N.amplitude p) :
            Space (N.profiles.count + 1)),
          Real.log (endpointChartClock (P := P) p leftEndpoint x))).comp_of_eq
        (hcoeff.prod hleftLog) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hfinish : AnalyticAt ℝ
      (fun y : Space 4 =>
        (Fin.snoc
          (Fin.snoc
            (Fin.snoc (fun j => N.profiles.coefficient j p) (N.amplitude p))
            (Real.log (endpointChartClock (P := P) p leftEndpoint y)))
          (Real.log (endpointChartClock (P := P) p rightEndpoint y)) :
            Space (N.profiles.count + 3))) x := by
    have hraw :=
      (snocSpace_analytic (m := N.profiles.count + 2)
        ((Fin.snoc
            (Fin.snoc (fun j => N.profiles.coefficient j p) (N.amplitude p))
            (Real.log (endpointChartClock (P := P) p leftEndpoint x)) :
              Space (N.profiles.count + 2)),
          Real.log (endpointChartClock (P := P) p rightEndpoint x))).comp_of_eq
        (hstart.prod hrightLog) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hraw :=
    (snocSpace_analytic (m := N.profiles.count + 3)
      ((Fin.snoc
          (Fin.snoc
            (Fin.snoc (fun j => N.profiles.coefficient j p) (N.amplitude p))
            (Real.log (endpointChartClock (P := P) p leftEndpoint x)))
          (Real.log (endpointChartClock (P := P) p rightEndpoint x)) :
            Space (N.profiles.count + 3)),
        endpointChartState (P := P) p leftEndpoint x)).comp_of_eq
      (hfinish.prod hstate) rfl
  rw [Function.comp_def] at hraw
  unfold endpointPowerArgument
  exact hraw

/-- The chart gap is analytic at a proposed endpoint whose chart points lie in
the scalar region and whose packed argument lies in the kernel domain. -/
theorem endpointPowerGap_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) {x : Space 4}
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hdom : endpointPowerArgument N p x ∈ K.domain) :
    AnalyticAt ℝ (endpointPowerGap N p K) x := by
  have hstate :=
    endpointChartState_analytic p rightEndpoint (rightEndpoint_analytic x) hright
  have htransfer :=
    (K.transfer_analytic (endpointPowerArgument N p x) hdom).comp
      (endpointPowerArgument_analytic N p hleft hright)
  rw [Function.comp_def] at htransfer
  have hsub := hstate.sub htransfer
  have hEq :
      (fun y => endpointChartState (P := P) p rightEndpoint y) -
        (fun y => K.transfer (endpointPowerArgument N p y)) =
      endpointPowerGap N p K := by
    ext y
    simp [endpointPowerGap, Pi.sub_apply]
  rw [hEq] at hsub
  exact hsub

/-- On a neighborhood where the packed argument stays in the kernel domain and
the flow stays in the scalar region, the clock-power chart gap vanishes at
every zero of the mismatch. -/
theorem endpointPowerGap_vanish {P : ScalarIdentityPiece A} {ε : ℝ}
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
    ∀ᶠ y in 𝓝 x, G.mismatch y = 0 → endpointPowerGap N p K y = 0 := by
  filter_upwards [germ_power_transfer_gap_vanish N p G hp K hfield hinput hnear]
    with y hy hmiss
  rw [endpointPowerGap, hy hmiss, sub_self]

/-- The clock-power chart gap is an analytic multiple of the transverse
mismatch. -/
theorem endpoint_power_gap_factor {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) (hzero : G.mismatch x = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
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
    (hdom : endpointPowerArgument N p x ∈ K.domain)
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ K.domain) :
    ∃ u : Space 4 → ℝ, AnalyticAt ℝ u x ∧
      ∀ᶠ y in 𝓝 x, endpointPowerGap N p K y = G.mismatch y * u y :=
  germ_chart_gap_factor G hleftFlow hx hzero (endpointPowerGap N p K)
    (endpointPowerGap_analytic N p hleft hright K hdom)
    (endpointPowerGap_vanish N p G hp K hfield hinput hnear)

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.endpointPowerArgument_analytic
#print axioms Hilbert16.BoxKernels.endpointPowerGap_analytic
#print axioms Hilbert16.BoxKernels.endpointPowerGap_vanish
#print axioms Hilbert16.BoxKernels.endpoint_power_gap_factor
