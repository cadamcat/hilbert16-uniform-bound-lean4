import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
/-!
# Analytic factors for regular first integrals at endpoint mismatches

At an endpoint flow germ the regular first integral is constant along the
flow, so the endpoint-state difference reduces to a transverse divided
difference. The factor is the averaged transverse derivative along the
closing segment; it is analytic and nonvanishing near the reference
endpoints.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Hilbert16.EndpointIntegrals

open Hilbert16.Blueprint

/-- The transverse unit direction complementary to the clock. -/
def perpDirection (horizontal : Bool) : Plane :=
  if horizontal then (0, 1) else (1, 0)

/-- Rebuild a plane point from its clock and transverse coordinates. -/
def fromClockTransverse (horizontal : Bool) (c w : ℝ) : Plane :=
  if horizontal then (c, w) else (w, c)

theorem fromClockTransverse_clock (horizontal : Bool) (c w : ℝ) :
    physicalClock horizontal (fromClockTransverse horizontal c w) = c := by
  cases horizontal <;> simp [physicalClock, fromClockTransverse]

theorem fromClockTransverse_perp (horizontal : Bool) (c w : ℝ) :
    physicalClock (!horizontal) (fromClockTransverse horizontal c w) = w := by
  cases horizontal <;> simp [physicalClock, fromClockTransverse]

theorem clock_perp_decompose (horizontal : Bool) (z : Plane) :
    z = fromClockTransverse horizontal
      (physicalClock horizontal z) (physicalClock (!horizontal) z) := by
  cases horizontal <;> rcases z with ⟨a, b⟩ <;> simp [physicalClock, fromClockTransverse]

/-- The hit point of the germ flow. -/
def hitPoint {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (x : Space 4) : Plane :=
  G.flow x (G.time x)

theorem hitPoint_analyticOn {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) : AnalyticOnNhd ℝ (hitPoint G) G.room :=
  G.endpoint_analytic

/-- A first integral with vanishing derivative along the field is constant
along each germ trajectory staying in its domain. -/
theorem first_integral_const_on_trajectory
    {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) {x : Space 4} (hx : x ∈ G.room)
    {region : Set Plane} {integral : Plane → ℝ}
    (hstays : ∀ t ∈ Icc (0 : ℝ) (G.time x), G.flow x t ∈ region)
    (han : AnalyticOnNhd ℝ integral region)
    (hconst : ∀ z ∈ region, fderiv ℝ integral z (V.toFun z) = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (G.time x)) :
    integral (G.flow x t) = integral (G.flow x 0) := by
  have hpos : 0 < G.time x := G.time_positive x hx
  have hcont : ContinuousOn (fun s => integral (G.flow x s)) (Icc 0 (G.time x)) := by
    apply ContinuousOn.comp
    · exact (han.differentiableOn).continuousOn
    · exact (fun s hs => (G.solution x hx s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact hstays s hs
  have hderiv : ∀ s ∈ Ico (0 : ℝ) (G.time x),
      HasDerivWithinAt (fun s => integral (G.flow x s)) 0 (Ici s) s := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) (G.time x) := Ico_subset_Icc_self hs
    have hmem : G.flow x s ∈ region := hstays s hsIcc
    have hflow : HasDerivAt (G.flow x) (V.toFun (G.flow x s)) s :=
      G.solution x hx s hsIcc
    have hdiff : DifferentiableAt ℝ integral (G.flow x s) :=
      (han _ hmem).differentiableAt
    have hcomp : HasDerivAt (fun s => integral (G.flow x s))
        ((fderiv ℝ integral (G.flow x s)) (V.toFun (G.flow x s))) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s hflow
    rw [hconst _ hmem] at hcomp
    exact hcomp.hasDerivWithinAt
  exact constant_of_has_deriv_right_zero hcont hderiv t ht

end Hilbert16.EndpointIntegrals
