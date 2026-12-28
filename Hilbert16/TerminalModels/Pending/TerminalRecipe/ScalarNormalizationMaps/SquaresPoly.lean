import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # The sum-of-squares polynomial is the scalar polynomial -/

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The selected output maps include the operands of the polynomial on
the selected scalar's core. -/
def ScalarNormalizationSourceData.MappedSquares
    {a n m extra : ℕ} {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    {source : TerminalRawPacketData T}
    {input : ContextPacketSource source.context.core source.context.data
      (fun j => (source.raw j).core)}
    (N : ScalarNormalizationSourceData source input) : Prop :=
  (∃ evaluate, N.outputSource = .maps evaluate) ∧
    N.normalization.scalar.core =
      Hilbert16.PacketCalculus.polyOrdinaryTerminalCore N.recipe.squares.tuple
        (Hilbert16.RawPackets.sumSquaresPoly T.equationCount)

/-- The retained squares polynomial is the scalar sum-of-squares polynomial.
Both are the same finite fold of pairwise products.
Source: `11-counting.tex:872–879`; `04-calculus.tex:245–313`. -/
theorem squaresPolynomial_eq_sumSquaresPoly (s : ℕ) :
    squaresPolynomial s = Hilbert16.RawPackets.sumSquaresPoly s := rfl

end Hilbert16.TerminalModels.TerminalRecipe
