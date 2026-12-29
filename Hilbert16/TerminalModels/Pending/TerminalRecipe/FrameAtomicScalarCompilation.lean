import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedFacts
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.PerResidual
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
/-! # Retained scalar compilation of atomic packets on a frame -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers

/-- The sourced normalization and the assembly selected from that exact
normalization, with all metadata and output-field identities retained.
Source: 11-counting.tex:872–894,911–923. -/
structure SourceScalarCompilation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T) where
  normalization : ScalarNormalizationSourceData source source.raw_source
  assembly : ScalarAssemblyRecipeData source normalization.normalization

end Hilbert16.TerminalModels.TerminalRecipe
