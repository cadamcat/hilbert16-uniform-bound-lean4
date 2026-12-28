import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.FormalSeriesOfTails
import Hilbert16.AdditiveB.Pending.FormalTailGevrey
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The formal slow series of the residual coefficients

The formal residual coefficients are defined by the field alone. On fixed
fractions of the field's boxes they are analytic, and whole fixed-side tails
have weighted coefficient majorants whose sums are Gevrey of order one in the
slow order; the fixed-side formal tails converge on the fast radius.
Source: `06-additive.tex:285–316,416–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The formal series of the residual coefficients on any rooms below a fixed fraction of the
field's boxes, the fraction depending only on the room data.
Source: `06-additive.tex:285–316,416–560`. -/
theorem exists_residual_formal_series : ∃ c : AdditiveBRoomData → ℝ,
    (∀ D, 0 < c D ∧ c D ≤ 1 / 16) ∧
    ∀ (S : AdditiveBSpec) (ρ o f : ℝ), 0 < ρ → ρ ≤ c (additiveBRoomData S) * min 1 S.profileRadius →
      0 < o → o ≤ c (additiveBRoomData S) * min S.parameterRadius S.stateRadius →
      0 < f → f ≤ c (additiveBRoomData S) * S.profileRadius →
      ∃ F : ResidualFormalSeries S, F.profileRadius = ρ ∧ F.ordinaryRadius = o ∧
        F.fastRadius = f ∧ F.coefficient = residualFormalCoeffs S := by
  obtain ⟨c, hc, htail⟩ := residual_formal_tail_gevrey
  refine ⟨c, hc, fun S ρ o f hρ hρc ho hoc hf hfc => ?_⟩
  obtain ⟨hc0, hc16⟩ := hc (additiveBRoomData S)
  have hP0 : 0 < min 1 S.profileRadius := lt_min one_pos S.profileRadius_positive
  have hP1 : min 1 S.profileRadius ≤ 1 := min_le_left _ _
  have hPP : min 1 S.profileRadius ≤ S.profileRadius := min_le_right _ _
  have hO0 : 0 < min S.parameterRadius S.stateRadius :=
    lt_min S.parameterRadius_positive S.stateRadius_positive
  have hcP : c (additiveBRoomData S) * min 1 S.profileRadius ≤ min 1 S.profileRadius / 16 := by
    nlinarith
  have hcO : c (additiveBRoomData S) * min S.parameterRadius S.stateRadius ≤
      min S.parameterRadius S.stateRadius / 16 := by
    nlinarith
  refine residual_formal_series_of_tails S hρ ho hf hρc hoc hfc ?_ ?_ (htail S)
  · exact le_min (by linarith) (by linarith)
  · linarith

end Hilbert16.AdditiveB
