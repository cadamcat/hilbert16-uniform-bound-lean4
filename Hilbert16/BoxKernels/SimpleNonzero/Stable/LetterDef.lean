import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.LetterSystem
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.StableRoom.Kernel
/-!
# Stable letters

A stable letter carries the stable library of its room and a finite
expression system.
Source: 10-terminal.tex:331–349; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzStData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzStData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- A stable letter. -/
def letter (lib : RetestablePrimitiveLibrary (.stable (nzStableSpec Fm hlam G.rev G.C)
      G.M.certificate)) : TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := StDim N + 1 + 1
  parameter := letterParam L0 N
  presentation := G.presentation L0 i j
  certificate := .primitive (.stable _ G.M.certificate) lib G.M.stateRoom
  expressionSystem := Classical.choice (G.exists_system L0 i j lib)

end NzStData

end Hilbert16.BoxKernels
