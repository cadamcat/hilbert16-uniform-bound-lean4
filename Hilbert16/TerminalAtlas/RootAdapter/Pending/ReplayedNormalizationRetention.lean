import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.FrameMaps.CanonicalMonomialSourcePreparation
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMonomialFamily
/-! # Retaining the selected normalized residuals

The normalized operands on the expanded chart keep the old real values
and signed terminal arrays when the selected unshifted residuals do.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:864–894`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.EliminationCharts Refinement

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected residual core before the displayed normalization. -/
def residualCoreOfShift {C : RealFlagCoordinates F n b} {f : RootExpression C}
    (Q : PacketCore Tag F n b) : (γ : Option (Space m)) →
    Occurrences Tag (f.shift γ) → PacketCore Tag F n b
  | none, _ => Q
  | some _, w => w.1 0

end Hilbert16.CleanRoom.Joint
