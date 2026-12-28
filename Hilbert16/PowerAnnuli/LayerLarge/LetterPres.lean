import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LetterAnalytic
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLetter
/-!
# Residual layer letters: presentations

The presentation of a residual layer letter runs the library kernel of the
layer room once, at the explicit kernel arguments; its output coordinate is
the backward-trimmed residual and its mismatch is the output minus the
transfer of the arguments.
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

theorem base_open : IsOpen (G.base L0 i j) := by
  obtain ⟨hopen, hk, -⟩ := G.lyLetter_analytic L0 i j
  have hc : ContinuousOn (G.kargs L0 i j) (G.preSet L0 i j) := fun x hx =>
    (hk x hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hopen G.R.domain_open

/-- The kernel argument count of a residual layer letter. -/
abbrev argCount : ℕ :=
  1 + (G.spec.left.count + (G.spec.right.count + (1 + G.spec.ordinaryDimension)))

/-- The presentation of a residual layer letter. -/
def presentation :
    TerminalPresentation (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) G.argCount where
  kernel := G.R.kernel
  arguments := explicitGraph (G.base L0 i j) (G.base_open L0 i j) (G.kargs L0 i j)
    (fun _ hx => (G.lyLetter_analytic L0 i j).2.1 _ hx.1)
  argument_admissible := fun _ hx => hx.2
  outputCoordinate := G.output L0 i j
  output_analytic := fun x hx => (G.lyLetter_analytic L0 i j).2.2 x hx.1
  physicalMismatch := G.mismatch L0 i j
  mismatch_analytic := fun x hx =>
    ((G.lyLetter_analytic L0 i j).2.2 x hx.1).sub
      ((G.R.transfer_analytic _ hx.2).comp ((G.lyLetter_analytic L0 i j).2.1 x hx.1))
  tied_identity := fun _ _ => rfl

end LyLetterData

end Hilbert16.PowerAnnuli
