import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalModels.Pending.TerminalRecipe.CanonicalMonomialSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
/-! # One residual normalized with its monomial product retained -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- The normalized residual, its exponent, its context evaluation, and the
normalization recipe, kept as one witness before any later selection. -/
structure MapNormalizedResidual {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) where
  field : RealPacketField source.Tag source.signature source.ordinaryCount source.point
  exponent : Retest.FlagExponent source.scaleCount
  evalMap : PreparedPacketEvaluationMap source.context.core field.core
  recipe : ResidualNormalizationRecipe (source.raw j) exponent field
  positive : field.Positive
  flag : FieldFlagIdentity field source.coordinates
  room : field.core.realDomain ⊆ (source.raw j).core.realDomain
  normalization : ∀ x, x ∈ field.core.realDomain →
    (source.raw j).value x = field.monomial exponent x * field.value x
  free_domain : field.core.freeDomain = source.context.core.freeDomain
  backgroundAtlas : field.core.backgroundAtlas = source.context.core.backgroundAtlas
  background : field.core.background = source.context.core.background
  logarithm : field.core.logarithm = source.context.core.logarithm
  lift : field.core.realLift = source.context.core.realLift

/-- A formally zero residual stays the original packet at exponent zero. -/
def unchangedMapResidual {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount)
    (eval : PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (hzero : (source.raw j).core.tree.array.IsZero) :
    MapNormalizedResidual source j where
  field := source.raw j
  exponent := 0
  evalMap := eval
  recipe := .unchanged
  positive := hzero.positive
  flag := source.raw_flag j
  room := subset_rfl
  normalization := fun x _ =>
    (RealPacketField.zero_array_identity_normalization (source.raw j) hzero).2 x
  free_domain := source.free_domain j
  backgroundAtlas := source.backgroundAtlas j
  background := source.background j
  logarithm := source.logarithm j
  lift := source.lift j

end Hilbert16.TerminalModels.TerminalRecipe
