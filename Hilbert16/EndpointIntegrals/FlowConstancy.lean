import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Terminal.Presentations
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

/-- The hit point of the germ flow. -/
def hitPoint {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (x : Space 4) : Plane :=
  G.flow x (G.time x)

theorem hitPoint_analyticOn {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) : AnalyticOnNhd ℝ (hitPoint G) G.room :=
  G.endpoint_analytic

end Hilbert16.EndpointIntegrals
