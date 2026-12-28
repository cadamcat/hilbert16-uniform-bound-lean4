import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.ResonantRedo.ResonantRedoProof

/-!
# `resonant_scalar_redo`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

namespace Packages

/-- One rational weighting at a nonzero linear resonance suffices. New
exponent lists are fixed before choosing the old resonance widths and
generator sizes, so no repeated nonzero-resonance redo is needed.
Source: 09-subdivision.tex:556–650. -/
theorem resonant_scalar_redo {d a : ℕ} (A : PolynomialFieldFamily d a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∃ S : ScalarCover A,
      ∃ R : ResonanceSubdivision S ε', R.Regular := by apply @_root_.Hilbert16.Blueprint.Packages.resonant_scalar_redo_proof <;> assumption
