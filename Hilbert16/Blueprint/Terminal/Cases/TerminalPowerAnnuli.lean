import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.PowerAnnuli.PowerSkeleton
import Hilbert16.Preparation.Statements

/-!
# `terminal_power_annuli`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Nonlinear state powers or nonzero time powers give the power-swap,
comparable-power, bounded-action and additive annular alternatives. Proposed
endpoint normalizations remain graph variables. The catalogs are for a finite
refinement of the annulus by further subanalytic cuts (level sets of
subanalytic ratios and weights), each refined piece with its own form; the
amplitude is globally subanalytic on the piece, so these cuts are.
Source: 09-subdivision.tex:50–67; 10-terminal.tex:9–19,365–554,1135–1145. -/
theorem terminal_power_annuli (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))) →
        (N.statePower ≠ 1 ∨ N.clockPower ≠ 0) →
        P.HasLiteralChartAtlas → Nonempty (TerminalPieceSplit P ε) := _root_.Hilbert16.Blueprint.Packages.terminal_power_annuli_proof ..
