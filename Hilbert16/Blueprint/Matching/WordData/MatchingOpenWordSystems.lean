import Hilbert16.Blueprint.Matching.WordData.MatchingFromLetterSystems
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.UsesCatalog
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations

/-!
# `matching_open_word_systems`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Assemble finite terminal words and normalized connectors into fixed open
analytic matching systems. All endpoint-dependent data remain graph unknowns;
positive-margin completeness includes independent kernel domains.
Source: 11-counting.tex:249–430. -/
theorem matching_open_word_systems {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T) :
    ∃ W : OpenWordAtlas d, W.UsesCatalog T C :=
  matching_from_letter_systems T C (fun j => (C.letter j).expressionSystem)
