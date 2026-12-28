import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.LetterSystem
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.Form
/-!
# Damped additive letters

A damped additive letter carries the damped additive library of its room
and a finite expression system.
Source: 10-terminal.tex:281–330; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzAddData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- A damped additive letter. -/
def letter (lib : RetestablePrimitiveLibrary (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)
      G.M.certificate)) : TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := addDim (N.profiles.count + 1) N.factor.ordinaryCount
  parameter := letterParam L0 N
  presentation := G.presentation L0 i j
  certificate := .primitive (.additiveA _ G.M.certificate) lib G.M.stateRoom
  expressionSystem := Classical.choice (G.exists_system L0 i j lib)

end NzAddData

end Hilbert16.BoxKernels
