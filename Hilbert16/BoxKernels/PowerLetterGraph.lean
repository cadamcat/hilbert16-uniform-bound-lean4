import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.Rotation.ParameterFlow
import Hilbert16.TerminalModels.ConstantStateFlows
import Hilbert16.TerminalModels.EndpointFirstIntegral
import Hilbert16.BoxKernels.ExplicitGraph
import Hilbert16.TerminalModels.AnalyticInverse
import Hilbert16.TerminalModels.StateCoordinateLinear
import Hilbert16.TerminalModels.ConstantStateEndpoints
/-!
# Letter graph of an equal-end clock-power kernel

Coefficients and the amplitude are a field parameter. The four endpoint
coordinates carry the two clocks and the two chart states. On positive
clocks the branch packs the kernel argument: the coefficients, the
amplitude, the two endpoint logarithms, and the initial chart state.
The base is the preimage of one ball about an equal-end center, so every
point of the graph is an admitted argument of that ordinary kernel.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Joint dimension of the coefficient-amplitude parameter and four endpoints. -/
abbrev powerLetterDim (r : ℕ) := (r + 1) + 4

/-- Profile coefficients in the parameter block. -/
def powerLetterCoeff (x : Space (powerLetterDim r)) : Space r :=
  fun j => x (Fin.castAdd 4 j.castSucc)

/-- Amplitude in the parameter block. -/
def powerLetterAmplitude (x : Space (powerLetterDim r)) : ℝ :=
  x (Fin.castAdd 4 (Fin.last r))

/-- Endpoint block: two clocks and two chart states. -/
def powerLetterEndpoint (x : Space (powerLetterDim r)) : Space 4 :=
  fun i => x (Fin.natAdd (r + 1) i)

end Hilbert16.BoxKernels
