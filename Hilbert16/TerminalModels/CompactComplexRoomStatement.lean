import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Common larger complex room around compact normalized data -/

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric

/-- A compact normalized set has finitely many equal-radius charts with
four times that radius still inside the original open analytic domain.
The common radius and charts precede any later geometric tolerance.
Source: 09-subdivision.tex:115–145,384–401; 10-terminal.tex:64–80. -/
def compactComplexRoomClaim : Prop :=
  ∀ (n : ℕ) (K U : Set (ComplexSpace n)), IsCompact K → IsOpen U → K ⊆ U →
    ∃ (room : ℝ) (count : ℕ) (center : Fin count → ComplexSpace n),
      0 < room ∧ (∀ j, center j ∈ K ∧ ball (center j) (4 * room) ⊆ U) ∧
      ∀ x ∈ K, ∃ j, x ∈ ball (center j) room

end Hilbert16.TerminalModels
