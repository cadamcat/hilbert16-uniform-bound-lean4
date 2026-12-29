import Hilbert16.ScalarSubdivision.InitialScalarCover
import Hilbert16.ScalarSubdivision.NormalizedRationalBounds
/-! # Finite rational scalar subdivision -/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Rational pole configurations have finitely many actual zero-field,
uniform-box or normalized-annulus charts.
Source: 09-subdivision.tex:78–340. -/
theorem rational_scalar_subdivision_proof (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, ∃ A : PolynomialFieldFamily d a, ∃ S : ScalarCover A,
      S.InitialForms ε :=
  Hilbert16.ScalarSubdivision.rational_scalar_subdivision_of_rational_bounds
    Hilbert16.ScalarSubdivision.rational_jet_formula
    Hilbert16.ScalarSubdivision.normalized_rational_upper_bound d ε hε

end Hilbert16.Blueprint.Packages
