import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.BoxKernels.GermChartFactor
import Hilbert16.BoxKernels.GermTransferGap
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
import Hilbert16.BoxKernels.ScaledBranch
import Hilbert16.Challenge
/-!
# Analytic chart gap of a scale-free endpoint transfer

The proposed right chart state and the scale-free transfer of the packed
endpoint logarithms are analytic where both chart points lie in the scalar
region and the packed argument lies in the kernel domain. Their difference
vanishes on the zero-mismatch set, so it is an analytic multiple of the
transverse mismatch.
Source: 10-terminal.tex:160–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter Set
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Chart clock of a proposed endpoint in the scalar coordinate. -/
def endpointChartClock {P : ScalarIdentityPiece A} (p : Space a)
    (side : Space 4 → Plane) (y : Space 4) : ℝ :=
  (P.coordinate (Fin.append p (planeCoordinates (side y)))).1

/-- Chart state of a proposed endpoint in the scalar coordinate. -/
def endpointChartState {P : ScalarIdentityPiece A} (p : Space a)
    (side : Space 4 → Plane) (y : Space 4) : ℝ :=
  (P.coordinate (Fin.append p (planeCoordinates (side y)))).2

/-- Endpoint logarithms and the left chart state, packed as scale-free data. -/
def endpointLogData {P : ScalarIdentityPiece A} (p : Space a) (y : Space 4) :
    ℝ × ℝ × ℝ :=
  (Real.log (endpointChartClock (P := P) p leftEndpoint y),
    Real.log (endpointChartClock (P := P) p rightEndpoint y),
    endpointChartState (P := P) p leftEndpoint y)

/-- Difference between the proposed right chart state and the scale-free transfer. -/
def endpointChartGap {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (y : Space 4) : ℝ :=
  endpointChartState (P := P) p rightEndpoint y -
    K.transfer (endpointScaledArgument N p y)

theorem endpointChartClock_analytic {P : ScalarIdentityPiece A} (p : Space a)
    (side : Space 4 → Plane) {x : Space 4} (hside : AnalyticAt ℝ side x)
    (hregion : Fin.append p (planeCoordinates (side x)) ∈ P.region) :
    AnalyticAt ℝ (endpointChartClock (P := P) p side) x := by
  have hplane : AnalyticAt ℝ
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      (side x) :=
    analyticAt_fst.comp (P.coordinate_analytic p (side x) hregion)
  exact hplane.comp hside

theorem endpointChartState_analytic {P : ScalarIdentityPiece A} (p : Space a)
    (side : Space 4 → Plane) {x : Space 4} (hside : AnalyticAt ℝ side x)
    (hregion : Fin.append p (planeCoordinates (side x)) ∈ P.region) :
    AnalyticAt ℝ (endpointChartState (P := P) p side) x := by
  have hplane : AnalyticAt ℝ
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      (side x) :=
    analyticAt_snd.comp (P.coordinate_analytic p (side x) hregion)
  exact hplane.comp hside

theorem endpointChartLog_analytic {P : ScalarIdentityPiece A} (p : Space a)
    (side : Space 4 → Plane) {x : Space 4} (hside : AnalyticAt ℝ side x)
    (hregion : Fin.append p (planeCoordinates (side x)) ∈ P.region) :
    AnalyticAt ℝ (fun y => Real.log (endpointChartClock (P := P) p side y)) x := by
  have hclock := endpointChartClock_analytic p side hside hregion
  have hpos : 0 < endpointChartClock (P := P) p side x :=
    P.positive_clock _ hregion
  have hraw := (analyticAt_log hpos).comp hclock
  rw [Function.comp_def] at hraw
  exact hraw

theorem endpointLogData_analytic {P : ScalarIdentityPiece A} (p : Space a)
    {x : Space 4}
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    AnalyticAt ℝ (endpointLogData (P := P) p) x := by
  exact (endpointChartLog_analytic p leftEndpoint (leftEndpoint_analytic x) hleft).prod
    ((endpointChartLog_analytic p rightEndpoint (rightEndpoint_analytic x) hright).prod
      (endpointChartState_analytic p leftEndpoint (leftEndpoint_analytic x) hleft))

theorem endpointScaledArgument_eq_logData {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4) :
    endpointScaledArgument N p y =
      scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        (endpointLogData (P := P) p y).1 (endpointLogData (P := P) p y).2.1
        (endpointLogData (P := P) p y).2.2 := by
  unfold endpointScaledArgument endpointLogData endpointChartClock endpointChartState
  rfl

/-- The packed scale-free argument depends analytically on the proposed endpoint
wherever both chart points lie in the scalar region. -/
theorem endpointScaledArgument_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) {x : Space 4}
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    AnalyticAt ℝ (endpointScaledArgument N p) x := by
  have hraw :=
    (scaledPassageArgument_analytic (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (N.factor.ordinary p)
      (fun j => N.profiles.coefficient j p)
      (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
      (endpointLogData (P := P) p x)).comp
      (endpointLogData_analytic p hleft hright)
  rw [Function.comp_def] at hraw
  have hfun :
      (fun y =>
        scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
          (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
          (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
          (endpointLogData (P := P) p y).1 (endpointLogData (P := P) p y).2.1
          (endpointLogData (P := P) p y).2.2) =
      endpointScaledArgument N p := by
    funext y
    exact (endpointScaledArgument_eq_logData N p y).symm
  rw [hfun] at hraw
  exact hraw

/-- The chart gap is analytic at a proposed endpoint whose chart points lie in
the scalar region and whose packed argument lies in the kernel domain. -/
theorem endpointChartGap_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) {x : Space 4}
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hdom : endpointScaledArgument N p x ∈ K.domain) :
    AnalyticAt ℝ (endpointChartGap N p K) x := by
  have hstate :=
    endpointChartState_analytic p rightEndpoint (rightEndpoint_analytic x) hright
  have htransfer :=
    (K.transfer_analytic (endpointScaledArgument N p x) hdom).comp
      (endpointScaledArgument_analytic N p hleft hright)
  rw [Function.comp_def] at htransfer
  have hsub := hstate.sub htransfer
  have hEq :
      (fun y => endpointChartState (P := P) p rightEndpoint y) -
        (fun y => K.transfer (endpointScaledArgument N p y)) =
      endpointChartGap N p K := by
    ext y
    simp [endpointChartGap, Pi.sub_apply]
  rw [hEq] at hsub
  exact hsub

/-- On a neighborhood where the packed argument stays in the kernel domain and
the flow stays in the scalar region, the chart gap vanishes at every zero of
the mismatch. -/
theorem endpointChartGap_vanish {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4}
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointScaledArgument N p y ∈ K.domain) :
    ∀ᶠ y in 𝓝 x, G.mismatch y = 0 → endpointChartGap N p K y = 0 := by
  filter_upwards [germ_endpoint_transfer_gap_vanish N hpow p G hp K hfield hinput hnear]
    with y hy hmiss
  rw [endpointChartGap, endpointChartState, hy hmiss, sub_self]

/-- The chart gap is an analytic multiple of the transverse mismatch. -/
theorem endpoint_chart_gap_factor {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) (hzero : G.mismatch x = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hdom : endpointScaledArgument N p x ∈ K.domain)
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointScaledArgument N p y ∈ K.domain) :
    ∃ u : Space 4 → ℝ, AnalyticAt ℝ u x ∧
      ∀ᶠ y in 𝓝 x, endpointChartGap N p K y = G.mismatch y * u y :=
  germ_chart_gap_factor G hleftFlow hx hzero (endpointChartGap N p K)
    (endpointChartGap_analytic N p hleft hright K hdom)
    (endpointChartGap_vanish N hpow p G hp K hfield hinput hnear)

#print axioms endpointChartClock_analytic
#print axioms endpointChartState_analytic
#print axioms endpointChartLog_analytic
#print axioms endpointLogData_analytic
#print axioms endpointScaledArgument_eq_logData
#print axioms endpointScaledArgument_analytic
#print axioms endpointChartGap_analytic
#print axioms endpointChartGap_vanish
#print axioms endpoint_chart_gap_factor

end Hilbert16.BoxKernels
