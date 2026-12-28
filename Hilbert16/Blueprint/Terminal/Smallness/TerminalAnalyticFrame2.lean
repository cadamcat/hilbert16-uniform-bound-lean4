import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FramedScalarCover
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.AnalyticFrame

/-!
# `terminal_analytic_frame`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Contact refinements and state boxes retain finite exponent lists and
uniform larger analytic room before any final profile smallness is requested.
The one-redo preparation fixes nonzero resonance rate margins at this stage.
Source: 09-subdivision.tex:115–145,365–401,597–650,746–795. -/
theorem terminal_analytic_frame {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (ε : ℝ) (hε : 0 < ε)
    (R : ResonanceSubdivision S ε) (hR : R.Regular) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ S' : ScalarCover A, Nonempty (ScalarCoverRefinement S S') ∧
        Nonempty (FramedScalarCover S' F η) := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.terminal_analytic_frame_proof <;> assumption
