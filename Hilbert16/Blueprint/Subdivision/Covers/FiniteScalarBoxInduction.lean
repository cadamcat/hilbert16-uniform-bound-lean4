import Hilbert16.Blueprint.Subdivision.Covers.InitialForms
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.ScalarSubdivision.FiniteScalarBoxInduction

/-!
# `finite_scalar_box_induction`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

namespace Packages

/-- Finite induction on jet order, with the bounded-field continuation
alternative, produces nozero/simple-root boxes and monomial annuli.
The final profile smallness is chosen after the finite root-chart margins.
Source: 09-subdivision.tex:343–595. -/
theorem finite_scalar_box_induction {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε) (hS : S.InitialForms ε) :
    ∃ T : ScalarCover A, Nonempty (ScalarCoverRefinement S T) ∧ T.TerminalForms ε := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.finite_scalar_box_induction_proof <;> assumption
