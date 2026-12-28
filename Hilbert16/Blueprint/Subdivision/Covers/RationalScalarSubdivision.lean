import Hilbert16.Blueprint.Subdivision.Covers.InitialForms
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.ScalarSubdivision.RationalSubdivision

/-!
# `rational_scalar_subdivision`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

namespace Packages

/-- Normalize all real and complex pole configurations, including comparable
pole distances, and obtain pole-free uniform-jet boxes or exact annuli.
Zero coefficients and all degree degeneracies are retained.
Source: 09-subdivision.tex:78–340. -/
theorem rational_scalar_subdivision (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, ∃ A : PolynomialFieldFamily d a, ∃ S : ScalarCover A,
      S.InitialForms ε := by apply @_root_.Hilbert16.Blueprint.Packages.rational_scalar_subdivision_proof <;> assumption
