import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSelection
/-! # A common system with its selected source compilation

The supplied residual family is normalized once. Its normalization source,
assembly, and scalar recipe remain tied to the same selected common system.
Source: 04-calculus.tex:245–354; 11-counting.tex:872–894,911–923.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- A common system keeps the compilation of the supplied raw residuals.
The assembly stores the complete context, raw, normalized and scalar metadata
identities; its output is the system retained here. -/
structure ConstructedCommonSystemSource {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (raw : ConstructedRawData T) where
  compilation : SourceScalarCompilation raw.packet
  scalar_recipe : FiniteFieldRecipe compilation.assembly.system.scalar

/-- Erase the compilation without changing its selected common system. -/
def ConstructedCommonSystemSource.erase {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    {raw : ConstructedRawData T} (C : ConstructedCommonSystemSource raw) :
    ConstructedCommonSystem T where
  packet := C.compilation.assembly.system
  scalar_recipe := C.scalar_recipe

end Hilbert16.TerminalModels.TerminalRecipe
