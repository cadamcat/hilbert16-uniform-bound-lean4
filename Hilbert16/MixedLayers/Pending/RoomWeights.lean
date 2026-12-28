import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRoomConstants
/-!
# The state weights of the room
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/- Proof sketch. With `R_s = S.stateRadius > 0` (`S.stateRadius_positive`): `σ = 2 / R_s`, `r = R_s / 16`, `εg = R_s / (4096 · 2^n)` as `ℝ≥0` (`Real.toNNReal_div`, `Real.coe_toNNReal`, `NNReal.eq`). Then `σ r = 1/8`, `σ εg = 1 / (2048 · 2^n) ≤ 1/4`, `εg ≤ r` (`2^n ≥ 1`), `r εK = r (εH / r) = εH` (`mul_div_cancel₀`, `r ≠ 0`); coerce with `ENNReal.coe_mul`, `ENNReal.coe_le_coe`. -/
/-- The state weights of the room: the Cauchy factor times the state weight and the graph target is small, the graph target is below the state weight, and the input target is the state weight times the derivative target. -/
theorem room_weights (S : MixedSpec) :
    ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * (roomStateWeight (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 4 ∧
      ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 4 ∧
      roomGraphTarget (mixedRoomData S) ≤ roomStateWeight (mixedRoomData S) ∧
      roomStateWeight (mixedRoomData S) * roomDerivTarget (mixedRoomData S) =
        roomInputTarget (mixedRoomData S) ∧
      roomStateWeight (mixedRoomData S) ≠ 0 := by
  have hs : 0 < S.stateRadius := S.stateRadius_positive
  have hσ : ((2 / S.stateRadius).toNNReal : ℝ) = 2 / S.stateRadius :=
    Real.coe_toNNReal _ (div_nonneg (by norm_num) hs.le)
  have hstate : (roomStateWeight (mixedRoomData S) : ℝ) = S.stateRadius / 16 := by
    rw [roomStateWeight, NNReal.coe_div,
      show (mixedRoomData S).stateRadius = S.stateRadius from rfl,
      Real.coe_toNNReal _ hs.le]
    push_cast
    ring
  have hgraph : (roomGraphTarget (mixedRoomData S) : ℝ) =
      S.stateRadius / (4096 * (2 : ℝ) ^ roomCount (mixedRoomData S)) := by
    rw [roomGraphTarget, NNReal.coe_div,
      show (mixedRoomData S).stateRadius = S.stateRadius from rfl,
      Real.coe_toNNReal _ hs.le]
    push_cast
    rfl
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ roomCount (mixedRoomData S) := by
    exact one_le_pow₀ (by norm_num)
  have hstateSmall :
      ((2 / S.stateRadius).toNNReal : ℝ≥0) * roomStateWeight (mixedRoomData S) ≤
        (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_le_coe.1
    rw [NNReal.coe_mul, hσ, hstate]
    calc
      (2 / S.stateRadius) * (S.stateRadius / 16) = 1 / 8 := by
        field_simp [ne_of_gt hs]
        norm_num
      _ ≤ (1 / 4 : ℝ) := by norm_num
  have hgraphSmall :
      ((2 / S.stateRadius).toNNReal : ℝ≥0) * roomGraphTarget (mixedRoomData S) ≤
        (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_le_coe.1
    rw [NNReal.coe_mul, hσ, hgraph]
    calc
      (2 / S.stateRadius) *
          (S.stateRadius / (4096 * (2 : ℝ) ^ roomCount (mixedRoomData S))) =
          2 / (4096 * (2 : ℝ) ^ roomCount (mixedRoomData S)) := by
        field_simp [ne_of_gt hs]
      _ ≤ (1 / 4 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hpow]
  have hgraphLe : roomGraphTarget (mixedRoomData S) ≤
      roomStateWeight (mixedRoomData S) := by
    apply NNReal.coe_le_coe.1
    rw [hgraph, hstate, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hden : 16 ≤ 4096 * (2 : ℝ) ^ roomCount (mixedRoomData S) := by
      nlinarith [hpow]
    exact mul_le_mul_of_nonneg_left hden hs.le
  have hstatePos : 0 < roomStateWeight (mixedRoomData S) := by
    rw [roomStateWeight, show (mixedRoomData S).stateRadius = S.stateRadius from rfl]
    exact div_pos (Real.toNNReal_pos.2 hs) (by norm_num)
  have hstateNonzero : roomStateWeight (mixedRoomData S) ≠ 0 := hstatePos.ne'
  have hderiv : roomStateWeight (mixedRoomData S) *
      roomDerivTarget (mixedRoomData S) = roomInputTarget (mixedRoomData S) := by
    rw [roomDerivTarget]
    exact mul_div_cancel₀ _ hstateNonzero
  have hquarter : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)).symm
  have hstateSmallENN :
      ((2 / S.stateRadius).toNNReal : ℝ≥0∞) *
          (roomStateWeight (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 4 := by
    rw [← ENNReal.coe_mul, hquarter, ENNReal.coe_le_coe]
    exact hstateSmall
  have hgraphSmallENN :
      ((2 / S.stateRadius).toNNReal : ℝ≥0∞) *
          (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 4 := by
    rw [← ENNReal.coe_mul, hquarter, ENNReal.coe_le_coe]
    exact hgraphSmall
  exact And.intro hstateSmallENN
    (And.intro hgraphSmallENN
      (And.intro hgraphLe (And.intro hderiv hstateNonzero)))

end Hilbert16.MixedLayers
