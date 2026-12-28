import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Topology.Separation.Basic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.ChartGapPartial
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.GermTransferGap
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.Challenge
/-!
# Neighborhood of a nonvanishing chart-gap factor

The analytic factor of a scale-free chart gap is nonzero at a mismatch
zero. Analyticity and continuity therefore give an open neighborhood on
which the factor stays analytic and nonzero, the chart gap remains the
product of the mismatch by that factor, and the packed endpoint stays in
the kernel domain.
Source: 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- An open neighborhood of a mismatch zero carries a nonvanishing analytic
factor of the chart gap. -/
theorem endpoint_chart_gap_factor_room
    {P : ScalarIdentityPiece A} {ε : ℝ}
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
    ∃ room : Set (Space 4), IsOpen room ∧ x ∈ room ∧
      (∀ y ∈ room, y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointScaledArgument N p y ∈ K.domain) ∧
      ∃ u : Space 4 → ℝ, AnalyticOnNhd ℝ u room ∧
        (∀ y ∈ room, endpointChartGap N p K y = G.mismatch y * u y) ∧
        (∀ y ∈ room, u y ≠ 0) := by
  obtain ⟨u, hu, hid, hne⟩ :=
    endpoint_chart_gap_factor_ne_zero N hpow p G hleftFlow hp hx hzero hleft hright K
      hfield hinput hdom hnear
  obtain ⟨r, hr, hball⟩ := hu.exists_ball_analyticOnNhd
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.mp hid
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.mp (hu.continuousAt.eventually_ne hne)
  obtain ⟨nset, hn, hno, hxn⟩ := mem_nhds_iff.mp hnear
  let room : Set (Space 4) := Metric.ball x r ∩ t ∩ s ∩ nset
  have hopen : IsOpen room :=
    ((Metric.isOpen_ball.inter hto).inter hso).inter hno
  have hxroom : x ∈ room :=
    ⟨⟨⟨Metric.mem_ball_self hr, hxt⟩, hxs⟩, hxn⟩
  refine ⟨room, hopen, hxroom, ?_, u, ?_, ?_, ?_⟩
  · intro y hy
    exact hn hy.2
  · intro y hy
    exact hball y hy.1.1.1
  · intro y hy
    exact ht hy.1.1.2
  · intro y hy
    exact hs hy.1.2

#print axioms endpoint_chart_gap_factor_room

end Hilbert16.BoxKernels
