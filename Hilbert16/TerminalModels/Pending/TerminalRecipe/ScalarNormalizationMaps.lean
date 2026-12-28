import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.AllZero
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.Mixed
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # Retaining the finite recipe of the constructed normalized scalar -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Strengthen the concrete map normalization construction,
retaining the same witnesses before each existential projection. In the
all-zero branch retain the raw tuple and its selected polynomial packet;
every normalization certificate is unchanged. Otherwise choose the finite
common lower exponent, then for each nonzero residual select the full-room
canonical monomial with its Taylor unit before forming the raw times monomial
polynomial. Its shiftedField has that same product core/data. Include its
MonomialProductRecipe in the per-residual witness, alongside the existing
flags, positivity, rooms and normalization identity. Zero residuals remain
unchanged. The selected normalized tuple and final squares packet supply
RealPolynomialRecipe on the scalar's exact core/data. Reuse the public
algebra/flag/room lemmas in RawPackets.Scalar; build the polynomial packets
with the proved map constructor rather than the admitted package aliases.
No primitive-library membership is inferred from the raw fields.
Source: `04-calculus.tex:245–354`; `11-counting.tex:872–879`.
-/
/-- The actual map normalization producer returns its same residual fields
and scalar together with their finite normalization and squares recipe. -/
theorem exists_scalarNormalization_source_mappedSquares {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (hzero : ∀ q, sequence q ∈ G.zeros) (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    ∃ N : ScalarNormalizationSourceData source (.maps eval), N.MappedSquares := by
  classical
  by_cases hAllZero : ∀ j, (source.raw j).core.tree.array.IsZero
  · exact allZeroScalarNormalizationRecipeWithMappedSquares source eval hAllZero
  · exact mixedScalarNormalizationRecipeWithMappedSquares source eval

/-- The normalization retains the source for all its output fields. -/
theorem exists_scalarNormalization_source_maps {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (hzero : ∀ q, sequence q ∈ G.zeros) (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    Nonempty (ScalarNormalizationSourceData source (.maps eval)) := by
  obtain ⟨N, _⟩ := exists_scalarNormalization_source_mappedSquares hzero source eval
  exact ⟨N⟩

/-- The normalization and recipe from the same selected map construction. -/
theorem exists_scalarNormalization_recipe_maps {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (hzero : ∀ q, sequence q ∈ G.zeros) (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    Nonempty (Σ N : Hilbert16.RawPackets.ScalarNormalizationData source,
      ResidualScalarRecipe source.context source.raw N.normalized N.exponent N.scalar) := by
  obtain ⟨N⟩ := exists_scalarNormalization_source_maps hzero source eval
  exact ⟨N.erase⟩

end Hilbert16.TerminalModels.TerminalRecipe
