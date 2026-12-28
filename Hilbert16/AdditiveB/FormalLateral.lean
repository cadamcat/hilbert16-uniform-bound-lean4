import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.FormalSeries
import Hilbert16.AdditiveB.Pending.LateralBounds
import Hilbert16.AdditiveB.Pending.LateralRemainders
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Weighted Gevrey errors of the actual residual coefficients

On padded interiors, the actual fixed-side tails of any residual
transformation, after state differentiation and with weighted profile jets,
are bounded and differ from the optimal truncations of the formal residual
series by Gevrey remainders, with summable majorants on a fixed fraction of
the fast radius. Source: `06-additive.tex:416–694`.

The bounds come from Cauchy estimates at the anchor `min (R, 16 max (|w|, q))` and exponentially
close far anchors (`residual_lateral_bounds`); the remainders compare the actual coefficients
with the truncation of the formal series at the optimal order on squares about the working
point, then subtract formal terms (`residual_lateral_remainders_of_formal`).
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Weighted jet bounds and Gevrey errors of every actual residual transformation on rooms that
are a fixed fraction of its own, the fraction depending only on the room data.
Source: `06-additive.tex:416–694`. -/
theorem residual_lateral_estimates : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (ρ o f : ℝ),
      0 < ρ → ρ ≤ c (additiveBRoomData S) * T.profileRadius →
      0 < o → o ≤ c (additiveBRoomData S) * min T.parameterRadius T.stateRadius →
      0 < f → f ≤ c (additiveBRoomData S) * T.fastRadius →
      ResidualLateralEstimates T (residualFormalCoeffs S) ρ o f := by
  obtain ⟨c₁, hc₁, hbound⟩ := residual_lateral_bounds
  obtain ⟨c₂, hc₂, hrem⟩ := residual_lateral_remainders_of_formal exists_residual_formal_series
  refine ⟨fun D => min (c₁ D) (c₂ D), fun D => lt_min (hc₁ D) (hc₂ D), ?_⟩
  intro S T ρ o f hρ hρc ho hoc hf hfc
  have hP : 0 ≤ T.profileRadius := T.profileRadius_positive.le
  have hO : 0 ≤ min T.parameterRadius T.stateRadius :=
    (lt_min T.parameterRadius_positive T.stateRadius_positive).le
  have hF : 0 ≤ T.fastRadius := T.fastRadius_positive.le
  unfold ResidualLateralEstimates
  exact ⟨fun kind r d D => hbound T ρ o f hρ
      (hρc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hP)) ho
      (hoc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hO)) hf
      (hfc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hF)) kind r d D,
    fun kind r d D => hrem T ρ o f hρ
      (hρc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hP)) ho
      (hoc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hO)) hf
      (hfc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hF)) kind r d D⟩

end Hilbert16.AdditiveB
