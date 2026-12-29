import Mathlib.Topology.Order.Compact
import Hilbert16.Preparation.Statements
/-!
# Real bounds for analytic strong units

The closed argument cube is compact. A positive analytic function on a
neighborhood of that cube has a positive minimum and a finite maximum.
-/

namespace Hilbert16.Preparation

open Set

/-- The closed argument cube is compact in every finite dimension. -/
theorem isCompact_argumentCube (n : ℕ) : IsCompact (argumentCube n) := by
  have hc : IsCompact {x : Space n | ∀ j, x j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  simpa only [argumentCube, abs_le, mem_Icc] using hc

end Hilbert16.Preparation
