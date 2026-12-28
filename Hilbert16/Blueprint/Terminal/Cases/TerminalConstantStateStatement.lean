import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog

/-!
# The statement of `terminal_constant_state`

The type of one declaration of `Hilbert16.Blueprint.Terminal.Cases`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- The type of `Hilbert16.Blueprint.Packages.terminal_constant_state`. -/
def terminal_constant_state_wiredStatement : Prop :=
  ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (hatlas : P.HasLiteralStateAtlas),
    Nonempty (TerminalPieceCatalog P)
