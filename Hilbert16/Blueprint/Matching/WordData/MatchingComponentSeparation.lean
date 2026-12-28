import Hilbert16.Blueprint.Matching.WordData.ComponentSeparation
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.MatchingSystems.Components

/-!
# `matching_component_separation`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- A local endpoint on a compact nonsingular analytic periodic curve remains
on that curve throughout its connected regular analytic fiber component.
Source: 11-counting.tex:504–538. -/
theorem matching_component_separation {d : ℕ} (A : OpenWordAtlas d) :
    A.ComponentSeparation := by apply @_root_.Hilbert16.Blueprint.Packages.matching_component_separation_proof <;> assumption
