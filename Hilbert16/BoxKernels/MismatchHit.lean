import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateEndpoints
import Hilbert16.TerminalModels.ConstantStateFlows
import Hilbert16.TerminalModels.EndpointFirstIntegral
/-!
# Vanishing mismatch identifies the proposed endpoint

When the transverse mismatch of an endpoint germ vanishes, the proposed
right endpoint is the point where the flow meets the proposed clock.
Source: 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels

/-- A zero transverse mismatch means the proposed right endpoint is the
flow hit. -/
theorem mismatch_zero_right_eq_hit {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) {x : Space 4}
    (hx : x ∈ G.room) (hzero : G.mismatch x = 0) :
    rightEndpoint x = G.flow x (G.time x) := by
  have hcoords := same_clock_state_decomposition G.horizontalClock
    (G.flow x (G.time x)) (rightEndpoint x) (G.hitting x hx)
  have hmis :
      physicalClock (!G.horizontalClock) (rightEndpoint x) -
        physicalClock (!G.horizontalClock) (G.flow x (G.time x)) = 0 := by
    simpa [EndpointFlowGerm.mismatch] using hzero
  rw [hmis, zero_smul, add_zero] at hcoords
  simpa [coordinatesPlane_planeCoordinates] using congrArg coordinatesPlane hcoords

#print axioms mismatch_zero_right_eq_hit

end Hilbert16.BoxKernels
