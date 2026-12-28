import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.ResonantRedo.RedoComplete
/-! # One resonant redo at a nonzero linear resonance

The pole split fixes the exponent lists of all linear zero-time annuli before
any tolerance; the resonance widths, weighted preparations and rate margins
are fixed next, and only then the final tolerance. A single rational weighting
at a nonzero generator resonance, followed by one subdivision, leaves every
new linear annulus below its small-slope threshold. No second redo is needed.
Source: 09-subdivision.tex:556–650.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Hilbert16.ResonantRedo

/-- One rational weighting at a nonzero linear resonance suffices. New
exponent lists are fixed before choosing the old resonance widths and
generator sizes, so no repeated nonzero-resonance redo is needed.
Source: 09-subdivision.tex:556–650. -/
theorem resonant_scalar_redo_proof {d a : ℕ} (A : PolynomialFieldFamily d a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∃ S : ScalarCover A,
      ∃ R : ResonanceSubdivision S ε', R.Regular :=
  redo_complete_cover A ε hε

#print axioms Hilbert16.Blueprint.Packages.resonant_scalar_redo_proof

end Hilbert16.Blueprint.Packages
