import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems

/-!
# `WordMinorChart`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A generated regular minor chart retains the original word equation,
every strict original margin, and the square of its selected determinant.
Source: 11-counting.tex:475–538,611–666. -/
structure WordMinorChart (W : WordMatchingSystem) where
  system : OpenSystem W.parameters (2 * W.links + W.auxiliary) (W.links + W.auxiliary)
  determinant : OpenSystem.Expression W.system 0
  equation : system.equation = W.system.equation
  domain : ∀ z, z ∈ system.domain ↔ z ∈ W.system.domain ∧
    0 < (determinant.eval (fun j => z ⟨j.val, by simpa using j.isLt⟩)) ^ 2
  row_regular : system.RowRegular
  terminal : TerminalSystem system
