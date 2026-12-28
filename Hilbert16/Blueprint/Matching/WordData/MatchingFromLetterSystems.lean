import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.UsesCatalog
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.MatchingWords.MatchingFromLetterSystems

/-!
# `matching_from_letter_systems`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Concatenate the actual finite expression systems of the selected
letters. Retain independent copies when cyclic endpoint or parameter slots
repeat, impose their linear graph ties, and combine the admission margins.
The supplied complete open systems provide every equation and margin in the
terminal grammar before the word's targets are represented.
Source: 11-counting.tex:249–434. -/
theorem matching_from_letter_systems {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T)
    (systems : ∀ j, TerminalLetterSystem (C.letter j).presentation) :
    ∃ W : OpenWordAtlas d, W.UsesCatalog T C := by apply @_root_.Hilbert16.Blueprint.Packages.matching_from_letter_systems_proof <;> assumption
