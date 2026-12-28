import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.LogPackageProof

/-!
# `terminal_logarithmic_annuli`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Linear zero-time-exponent annuli split by slope and generator resonance.
Pure-state invariants, signed endpoint amplitudes and structural fast-layer
vanishing hold on the full independent kernel domain.
Source: 10-terminal.tex:558–762. -/
theorem terminal_logarithmic_annuli (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F →
        N.statePower = 1 → N.clockPower = 0 →
        P.HasLiteralChartAtlas → Nonempty (TerminalPieceCatalog P) := _root_.Hilbert16.Blueprint.Packages.terminal_logarithmic_annuli_proof ..
