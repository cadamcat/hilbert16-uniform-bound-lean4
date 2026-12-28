import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Pending.LetterSystem
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.StableKernel
/-!
# Ordinary letters

An ordinary letter carries the analytic extension of its passage flow and a
finite expression system.
Source: 10-terminal.tex:331–349; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzOrdData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzOrdData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- An ordinary letter. -/
def letter : TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := StDim N + 1 + 1
  parameter := letterParam L0 N
  presentation := G.presentation L0 i j
  certificate := .ordinary (G.M.flow.ordinaryExtension
    (stableKernel (nzStableSpec Fm hlam G.rev G.C)).role G.c₀ G.r₀ G.r₀_pos G.closedBall₀)
  expressionSystem := Classical.choice (G.exists_system L0 i j)

end NzOrdData

end Hilbert16.BoxKernels
