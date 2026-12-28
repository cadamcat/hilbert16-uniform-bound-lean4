import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.TerminalModels.AnnulusCells
import Hilbert16.TerminalModels.LaterFrameRootAssembly
/-! # The state-rate resonance zone of a monomial annulus

For state power `m ≠ 1` and clock power `λ ≠ 0`, put `q = λ / (m - 1)`. The
weighted state `u = z τ^q` has the Euler rate `u (q + A u^(m-1) F)`, with no
remaining clock power. Near the resonance `A u^(m-1) F = -q` the weighted
state is pinned, the generators not parallel to the weight are pure-time
profiles times powers of `u`, and the rate has a simple zero in `u` whose
derivative is `-(m - 1) q` up to the logarithmic state derivative of the
factor. Where those generators are small, this is a regular simple-root box
in the chart of the rescaled weighted state (`AnnulusZoneRootBox`).
Source: 09-subdivision.tex:365–401,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The resonant weight `λ / (m - 1)`. -/
def annulusResonantWeight {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) : ℚ :=
  N.clockPower / ((N.statePower : ℚ) - 1)

end Hilbert16.TerminalModels
