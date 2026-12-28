import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame

/-!
# The statement of `terminal_logarithmic_annuli`

The type of one declaration of `Hilbert16.Blueprint.Terminal.Cases`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- The type of `Hilbert16.Blueprint.Packages.terminal_logarithmic_annuli`. -/
def terminal_logarithmic_annuli_wiredStatement : Prop :=
  ∀ (F : TerminalAnalyticFrame),
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F →
        N.statePower = 1 → N.clockPower = 0 →
        P.HasLiteralChartAtlas → Nonempty (TerminalPieceCatalog P)
