import Mathlib.Data.Set.Finite.List
import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.BoundaryPassages.Boundary
import Hilbert16.BoundaryPassages.Representations
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
/-! # Finite alphabets of bounded geometric passage words -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint

/-- All nonempty geometric words of length at most the prescribed bound. -/
def boundedGeometricWords (pieces lengthBound : ℕ) : Finset (List (GeometricLetter pieces)) :=
  ((List.finite_length_le (GeometricLetter pieces) lengthBound).toFinset).filter (· ≠ [])

@[simp] theorem mem_boundedGeometricWords {pieces lengthBound : ℕ}
    (w : List (GeometricLetter pieces)) :
    w ∈ boundedGeometricWords pieces lengthBound ↔ w ≠ [] ∧ w.length ≤ lengthBound := by
  simp [boundedGeometricWords, and_comm]

end Hilbert16.BoundaryPassages

namespace Hilbert16.Blueprint.Packages

end Hilbert16.Blueprint.Packages
