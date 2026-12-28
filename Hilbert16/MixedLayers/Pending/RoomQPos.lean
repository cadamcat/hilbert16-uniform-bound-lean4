import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastRoomGap
/-!
# Positivity of the room ratio
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/- Proof sketch. Unfold `roomQ`, `roomTau` and the targets for `D = mixedRoomData S` (fields by `rfl`). `S.stateRadius_positive`, `S.field.bound_positive` and `imbalanceGap_pos` give `0 < εg`, `0 < r`, `0 < εH`, `0 < εK`, `0 < σ`, `0 < γ` in `ℝ≥0` (`Real.toNNReal_pos`, `div_pos`, `pow_pos`); every `min` and quotient of positive terms is positive (`lt_min`, `div_pos`, `mul_pos`). -/
/-- The fast weight ratio of a room is positive. -/
theorem roomQ_pos (S : MixedSpec) : 0 < roomQ (mixedRoomData S) := by
  let D := mixedRoomData S
  have hs : 0 < D.stateRadius := by
    dsimp [D, mixedRoomData]
    exact S.stateRadius_positive
  have hb : 0 < D.fieldBound := by
    dsimp [D, mixedRoomData]
    exact S.field.bound_positive
  have hg : 0 < imbalanceGap D := imbalanceGap_pos D
  have hsN : 0 < D.stateRadius.toNNReal := Real.toNNReal_pos.mpr hs
  have hgN : 0 < (imbalanceGap D).toNNReal := Real.toNNReal_pos.mpr hg
  have hbN : 0 < D.fieldBound.toNNReal := Real.toNNReal_pos.mpr hb
  have hi : 0 < roomInputTarget D := by
    dsimp [roomInputTarget]
    positivity
  have hw : 0 < roomStateWeight D := by
    dsimp [roomStateWeight]
    positivity
  have hgraph : 0 < roomGraphTarget D := by
    dsimp [roomGraphTarget]
    positivity
  have hderiv : 0 < roomDerivTarget D := by
    dsimp [roomDerivTarget]
    exact div_pos hi hw
  have hsigma : 0 < roomSigma D := by
    dsimp [roomSigma]
    exact Real.toNNReal_pos.mpr (div_pos (by norm_num) hs)
  have hbound : 0 < roomBound D := by
    dsimp [roomBound]
    exact hbN
  have hgap : 0 < roomGap D := by
    dsimp [roomGap]
    exact hgN
  have hden : 0 < roomSigma D + roomDerivTarget D := add_pos hsigma hderiv
  have htau : 0 < roomTau D := by
    unfold roomTau
    apply lt_min
    · apply lt_min
      · dsimp [roomGraphTarget]
        positivity
      · exact div_pos (by positivity : 0 < 16 * roomStateWeight D * roomDerivTarget D) hden
    · exact div_pos (mul_pos hgap hi) (by positivity)
  change 0 < min (1 / (2 * ((roomCount D : ℝ≥0) + 1)))
    (roomTau D / (2 * ((roomCount D : ℝ≥0) + 1) * (roomBound D + 1)))
  apply lt_min
  · apply div_pos one_pos
    positivity
  · apply div_pos htau
    positivity

end Hilbert16.MixedLayers
