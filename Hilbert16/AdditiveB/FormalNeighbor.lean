import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.NeighborOfAnchor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Neighbouring anchors of the actual residual coefficients

For outer anchors `R ≤ R' ≤ 2R`, the actual fixed-side tails of any residual
transformation differ by `O(e^{-cR})` on the common radial working interval,
including at its inner radius, after state differentiation and with
weighted profile jets, with summable majorants on a fixed fraction of the
fast radius. The coefficients of two anchors solve the same equations on the
smaller polygon; their differences are transported index by index from the
decaying vertex, where only the larger anchor is nonzero, with the power term
conjugated away near the inner obstacle; the resulting bounds grow at most
geometrically in the index and are interpolated with the summable majorants
of the transformation. Source: `06-additive.tex:696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Exponentially close neighbouring anchors for every actual residual transformation on rooms
that are a fixed fraction of its own, the fraction depending only on the room data.
Source: `06-additive.tex:696–726`. -/
theorem residual_neighbor_comparisons : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (ρ o f : ℝ),
      0 < ρ → ρ ≤ c (additiveBRoomData S) * T.profileRadius →
      0 < o → o ≤ c (additiveBRoomData S) * min T.parameterRadius T.stateRadius →
      0 < f → f ≤ c (additiveBRoomData S) * T.fastRadius →
      ResidualNeighborComparisons T ρ o f := by
  refine ⟨fun _ => 1 / 16, fun _ => by norm_num, ?_⟩
  intro S T ρ o f hρ hρT ho hoT hf hfT
  have hT := T.fastRadius_positive
  exact residual_neighbor_of_anchor T ρ o f hρ (by linarith) ho (by linarith) hf (by linarith)

end Hilbert16.AdditiveB
