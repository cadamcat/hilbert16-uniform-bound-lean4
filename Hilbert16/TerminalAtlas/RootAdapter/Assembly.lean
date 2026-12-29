import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
/-! # The finite residual formula at the selected scalar anchors

The cofinal shift of the anchor sequence leaves the independent chart,
the residual expressions and the scalar packet unchanged.
Source: `04-calculus.tex:223–241,245–354,663–694`,
`11-counting.tex:838–894,911–923`.
-/

set_option maxHeartbeats 2400000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom Hilbert16.LocalElimination Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence}

/-- Use a single original frame for the raw residuals and for the
source of the normalization. The pointwise identity of the graph
equations is needed later only for recovery.
Source: `04-calculus.tex:95–109,223–241`, `11-counting.tex:838–879,911–923`. -/
def Residuals (D : TerminalRawPacketData T) : Prop :=
  RootFrame D.coordinates D.context.core ∧
  ∃ fs : Fin T.equationCount → RootExpression D.coordinates,
    ∀ j, (fs j).realizes (D.raw j)

end Hilbert16.TerminalAtlas.RootAdapter
