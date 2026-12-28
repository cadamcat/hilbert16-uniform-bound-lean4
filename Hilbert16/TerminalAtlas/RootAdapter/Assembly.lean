import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The finite residual formula at the selected scalar anchors

The cofinal shift of the anchor sequence leaves the independent chart,
the residual expressions and the scalar packet unchanged.
Source: `04-calculus.tex:223–241,245–354,663–694`,
`11-counting.tex:838–894,911–923`.
-/

set_option autoImplicit false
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

/-- Each chosen normalization uses either no shift or the actual
monomial of that residual. The resulting polynomial is the square sum
on precisely those fields.
Source: `04-calculus.tex:245–354`, `11-counting.tex:870–879`. -/
theorem square_formula {D : TerminalRawPacketData T} (src : Residuals D)
    (N : ScalarNormalizationSourceData D D.raw_source) :
    ∃ (fs : Fin T.equationCount → RootExpression D.coordinates)
      (γ : Fin T.equationCount → Option (Space D.scaleCount)),
      (RootExpression.assemble fs γ).realizes N.normalization.scalar := by
  obtain ⟨fs, hfs⟩ := src.2
  choose γ inputs using fun j => normalized (D.raw_flag j) (N.recipe.normalization j) (hfs j)
  exact ⟨fs, γ, polynomial N.recipe.squares (fun j => (fs j).shift (γ j)) inputs⟩

end Hilbert16.TerminalAtlas.RootAdapter
