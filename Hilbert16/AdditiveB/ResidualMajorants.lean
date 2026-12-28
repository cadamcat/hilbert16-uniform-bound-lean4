import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.Pending.ResidualMajorantAssembly
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Fixed-side majorants of the residual coefficients

For each fixed left multi-index the whole right tail converges on one fixed
fast radius, uniformly in the lateral side, the clocks and the anchor; the
same holds with the sides interchanged. The pure sides are small. The state
derivatives in the drift product are controlled by reserving state room at
each left (respectively right) degree. The coefficients are bounded by a
recursive majorant in weights that compensate the vertex balls, through the
weighted zero-data inverse of the lateral transport operator.
Source: `06-additive.tex:316–415`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/-- Every actual residual coefficient system on half the state box has fixed-side majorants
on a state disk and a fast radius that are fixed fractions of the model's boxes, the fractions
depending only on the room data, once the threshold is large enough for the model and the
profile room is a small enough fixed fraction.
Source: `06-additive.tex:316–415` (kernel `:333–347`, pure sides `:357–364`, tails
`:366–414`, reservoirs `:416–430`). -/
theorem exists_residual_majorants :
    ∃ cs cf : AdditiveBRoomData → ℝ, (∀ D, 0 < cs D ∧ cs D ≤ 1 / 64) ∧
      (∀ D, 0 < cf D ∧ cf D ≤ 1 / 64) ∧ ∀ S : AdditiveBSpec, ∃ θ : ℝ, 1 < θ ∧
      ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ ≤ G.threshold →
      ∀ profileRadius parameterRadius : ℝ, 0 < profileRadius →
        profileRadius ≤ cs (additiveBRoomData S) * min 1 S.profileRadius →
        0 < parameterRadius → parameterRadius ≤ S.parameterRadius →
      ∀ C : ResidualCoefficients S G profileRadius parameterRadius (S.stateRadius / 2),
        Nonempty (ResidualMajorants S G profileRadius parameterRadius
          (cs (additiveBRoomData S) * S.stateRadius) (cf (additiveBRoomData S) * S.profileRadius)
          C.transformCoefficient C.driftCoefficient) :=
  exists_residual_majorants_of_parts

end Hilbert16.AdditiveB
