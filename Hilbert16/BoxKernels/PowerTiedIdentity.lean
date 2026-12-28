import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerChartGap
import Hilbert16.BoxKernels.PowerGapPartial
import Hilbert16.BoxKernels.PowerLetter
import Hilbert16.BoxKernels.PowerLetterGraph
import Hilbert16.BoxKernels.PowerTransferGap
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
import Hilbert16.Challenge
/-!
# Tied endpoint identity of an equal-end clock-power letter

On a chart room the four endpoint coordinates are the chart clocks and the
chart states, and the letter parameter is the coefficient and the amplitude
at one parameter point. The packed kernel argument is then the clock-power
endpoint argument, so the letter mismatch is the chart gap. That gap is a
nonvanishing analytic multiple of the flow mismatch on the intersection of
the chart room, the factor room, and the half-radius letter base.
Source: 10-terminal.tex:180–195,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Appending a fixed coefficient-amplitude block is continuous in the endpoint. -/
theorem powerEqualEndAppend_continuous (c : Space r) (b : ℝ) :
    Continuous (fun y : Space 4 => Fin.append (Fin.snoc c b) y) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro y
  let pair : Space 4 → Space (r + 1) × Space 4 := fun z => (Fin.snoc c b, z)
  let app : Space (r + 1) × Space 4 → Space ((r + 1) + 4) := fun w => Fin.append w.1 w.2
  have happ : ContinuousAt app (pair y) :=
    (appendSpace_analytic (pair y)).continuousAt
  have hpair : ContinuousAt pair y :=
    (continuous_const.prodMk continuous_id).continuousAt
  simpa [pair, app, Function.comp_def] using happ.comp hpair

/-- Endpoints whose coefficient-amplitude append lies in one letter base. -/
def powerEqualEndEndpointSlice (c : Space r) (b : ℝ)
    (center : Space (r + 4)) (ρ : ℝ) : Set (Space 4) :=
  {y | Fin.append (Fin.snoc c b) y ∈ powerLetterBase center ρ}

theorem powerEqualEndEndpointSlice_open (c : Space r) (b : ℝ)
    (center : Space (r + 4)) (ρ : ℝ) :
    IsOpen (powerEqualEndEndpointSlice c b center ρ) := by
  have hEq : powerEqualEndEndpointSlice c b center ρ =
      (fun y : Space 4 => Fin.append (Fin.snoc c b) y) ⁻¹' powerLetterBase center ρ := by
    ext y
    simp [powerEqualEndEndpointSlice, mem_preimage]
  rw [hEq]
  exact IsOpen.preimage (powerEqualEndAppend_continuous c b)
    (powerLetterBase_open center ρ)

/-- Chart coordinates turn the letter packing into the clock-power argument. -/
theorem powerKernelArgument_eq_endpointPower
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4)
    (c : Space N.profiles.count) (b : ℝ)
    (hc : ∀ j, c j = N.profiles.coefficient j p)
    (hb : b = N.amplitude p)
    (hclockL : y 0 = endpointChartClock (P := P) p leftEndpoint y)
    (hstateL : y 1 = endpointChartState (P := P) p leftEndpoint y)
    (hclockR : y 2 = endpointChartClock (P := P) p rightEndpoint y) :
    powerKernelArgument (Fin.append (Fin.snoc c b) y) =
      endpointPowerArgument N p y := by
  rw [powerKernelArgument_append]
  rw [funext hc, hb, hclockL, hstateL, hclockR]
  unfold endpointPowerArgument
  rfl

/-- On an open set of chart endpoints, the equal-end letter's physical mismatch
is a nonvanishing analytic multiple of the flow mismatch. The letter depends
on the kernel ball and on the field only through the coefficient and the
amplitude. -/
theorem exists_power_equal_end_tied_identity
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) (hzero : G.mismatch e = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint e)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint e)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (center : Space (N.profiles.count + 4))
    (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ)
    (extension : OrdinaryKernelExtension K)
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
    (hnear : ∀ᶠ y in 𝓝 e,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ K.domain)
    (coefficient : PolynomialVectorField → Space N.profiles.count)
    (amplitude : PolynomialVectorField → ℝ)
    (hc : ∀ j, coefficient V j = N.profiles.coefficient j p)
    (hamplitude : amplitude V = N.amplitude p)
    (chartRoom : Set (Space 4)) (hchartOpen : IsOpen chartRoom) (heChart : e ∈ chartRoom)
    (hclockL : ∀ y ∈ chartRoom, y 0 = endpointChartClock (P := P) p leftEndpoint y)
    (hstateL : ∀ y ∈ chartRoom, y 1 = endpointChartState (P := P) p leftEndpoint y)
    (hclockR : ∀ y ∈ chartRoom, y 2 = endpointChartClock (P := P) p rightEndpoint y)
    (hstateR : ∀ y ∈ chartRoom, y 3 = endpointChartState (P := P) p rightEndpoint y)
    (heBase : Fin.append (Fin.snoc (coefficient V) (amplitude V)) e ∈
      powerLetterBase (r := N.profiles.count) center (ρ / 2)) :
    Nonempty (TiedEndpointIdentity
      (powerEqualEndLetter (r := N.profiles.count) K center ρ hρ hdom extension
        coefficient amplitude) V e G) := by
  have hpackE := powerKernelArgument_eq_endpointPower N p e (coefficient V) (amplitude V)
    hc hamplitude (hclockL e heChart) (hstateL e heChart) (hclockR e heChart)
  have hdomE : endpointPowerArgument N p e ∈ K.domain := by
    rw [← hpackE]
    exact powerDomain_subset hdom (powerHalf_subset center hρ heBase.2)
  obtain ⟨factorRoom, hopenF, heF, hstay, u, hu, hid, hnz⟩ :=
    endpoint_power_gap_factor_room N p G hleftFlow hp G.contains hzero hleft hright K
      hfield hinput hdomE hnear
  let room : Set (Space 4) := chartRoom ∩ factorRoom ∩
    powerEqualEndEndpointSlice (r := N.profiles.count)
      (coefficient V) (amplitude V) center (ρ / 2)
  have hopen : IsOpen room :=
    (hchartOpen.inter hopenF).inter
      (powerEqualEndEndpointSlice_open (coefficient V) (amplitude V) center (ρ / 2))
  have heSlice : e ∈ powerEqualEndEndpointSlice (r := N.profiles.count)
      (coefficient V) (amplitude V) center (ρ / 2) := by
    simpa [powerEqualEndEndpointSlice] using heBase
  have heRoom : e ∈ room := ⟨⟨heChart, heF⟩, heSlice⟩
  refine ⟨{
    room := room
    room_open := hopen
    contains := heRoom
    flow_room := fun y hy => (hstay y hy.1.2).1
    argument_room := by
      intro y hy
      have hmem : Fin.append (Fin.snoc (coefficient V) (amplitude V)) y ∈
          powerLetterBase (r := N.profiles.count) center (ρ / 2) := by
        simpa [powerEqualEndEndpointSlice] using hy.2
      simp only [powerEqualEndLetter, powerEqualEndPresentation, powerEqualEndLetterGraph,
        explicitArgumentGraph]
      exact hmem
    factor := u
    factor_analytic := hu.mono fun y hy => hy.1.2
    factor_nonzero := fun y hy => hnz y hy.1.2
    identity := by
      intro y hy
      have hpack := powerKernelArgument_eq_endpointPower N p y (coefficient V) (amplitude V)
        hc hamplitude (hclockL y hy.1.1) (hstateL y hy.1.1) (hclockR y hy.1.1)
      simp only [powerEqualEndLetter, powerEqualEndPresentation]
      rw [powerLetterEndpoint_append, hstateR y hy.1.1, hpack]
      change endpointPowerGap N p K y = u y * G.mismatch y
      rw [hid y hy.1.2, mul_comm]
  }⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerEqualEndAppend_continuous
#print axioms Hilbert16.BoxKernels.powerEqualEndEndpointSlice_open
#print axioms Hilbert16.BoxKernels.powerKernelArgument_eq_endpointPower
#print axioms Hilbert16.BoxKernels.exists_power_equal_end_tied_identity
