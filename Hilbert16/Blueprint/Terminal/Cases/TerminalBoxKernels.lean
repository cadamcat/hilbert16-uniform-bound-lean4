import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.TerminalBoxKernels
import Hilbert16.Preparation.Statements

/-!
# `terminal_box_kernels`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Small nozero boxes use integrated displacement bounds; simple-root boxes
use regular linearization followed by the one-rate, mixed or additive clock
alternative. The tolerance is fixed from the finite analytic frame before
fields, slopes or derivatives are selected. The catalogs are for a finite
refinement of the box by further subanalytic cuts (thresholds of subanalytic
magnitudes such as the action), each refined piece with its own form; the
amplitude is globally subanalytic on the piece, so these cuts are.
Source: 09-subdivision.tex:50–67; 10-terminal.tex:9–19,126–359,1135–1145. -/
theorem terminal_box_kernels (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε, N.FitsFrame F →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))) →
        P.HasLiteralChartAtlas → Nonempty (TerminalPieceSplit P ε) := _root_.Hilbert16.Blueprint.Packages.terminal_box_kernels_proof ..
