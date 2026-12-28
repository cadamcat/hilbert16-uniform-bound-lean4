import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalModels.ConstantStateCatalog

/-!
# `terminal_constant_state`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Constant transformed states have an ordinary zero-displacement transfer.
Their physical clock and endpoint coordinate remain regular.
Source: 09-subdivision.tex:749–757; 10-terminal.tex:9–49. -/
theorem terminal_constant_state {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (hatlas : P.HasLiteralStateAtlas) :
    Nonempty (TerminalPieceCatalog P) := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.terminal_constant_state_proof <;> assumption
