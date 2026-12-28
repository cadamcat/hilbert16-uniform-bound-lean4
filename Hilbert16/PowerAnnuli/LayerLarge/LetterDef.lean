import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.LetterPres
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LetterSystem
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Residual layer letters

A residual layer letter carries the library kernel of its layer room, the
layer certificate with its library and state room, and a finite expression
system. Its parameter is the literal chart parameter followed by the
amplitude, the profile coefficients and the ordinary block.
Source: 10-terminal.tex:519-530; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (lpDim)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

namespace LyLetterData

variable (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
  (i j : Fin L0.count)

/-- The residual layer letter. -/
def letter (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) : TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := G.argCount
  parameter := annLetterParam L0 N
  presentation := G.presentation L0 i j
  certificate := .primitive (.layer G.spec (G.R.certificate hthr)) lib G.R.stateRoom
  expressionSystem := Classical.choice (G.exists_lySystem L0 i j hthr lib)

end LyLetterData

end Hilbert16.PowerAnnuli
