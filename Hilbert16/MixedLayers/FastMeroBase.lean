import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAnalyticNorm
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastGraphBound
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomAssembly
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.RoomConstants
import Hilbert16.MixedLayers.Pending.RoomWeights
/-!
# Weighted-norm bounds at the room amplitude

For any fast weight whose ratio `2 w / R_p` is below the room ratio, the
graph, the state derivative and the state-constant row of the input
logarithm, the right side of the input equation and the detuning satisfy the
same smallness bounds as with the room weight.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {S : MixedSpec}

theorem roomInputTarget_le (S : MixedSpec) :
    (roomInputTarget (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 64 := by
  have h1 : roomInputTarget (mixedRoomData S) ≤ 1 / 64 := by
    unfold roomInputTarget
    have : (1 : ℝ≥0) ≤ 2 ^ roomCount (mixedRoomData S) := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    calc (64 : ℝ≥0) = 64 * 1 := (mul_one _).symm
      _ ≤ 64 * 2 ^ roomCount (mixedRoomData S) := by gcongr
  calc (roomInputTarget (mixedRoomData S) : ℝ≥0∞) ≤ ((1 / 64 : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast h1
    _ = 1 / 64 := by simp

/-- The basic bounds at a fast weight below the room ratio. -/
theorem mero_base (h : S.damped = true) {N : ℕ} {ρ : ℝ} (hρ : ρ ≤ S.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {w q : ℝ≥0}
    (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N) w (graphSer S x) ≤ roomGraphTarget (mixedRoomData S) ∧
    jnorm (rightSet S N) w (roomStateWeight (mixedRoomData S))
        (PowerSeries.derivative (inputSer S x)) ≤ roomDerivTarget (mixedRoomData S) ∧
    jnorm (rightSet S N) w (roomStateWeight (mixedRoomData S)) (inputRhsSer S x) ≤
        (roomGap (mixedRoomData S) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) ∧
    snorm (rightSet S N) w (PowerSeries.coeff 0 (inputSer S x)) ≤
        roomInputTarget (mixedRoomData S) ∧
    snorm (leftSet S N) w (betaSer S x) ≤
        (roomGap (mixedRoomData S) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) ∧
    jnorm (rightSet S N) w (roomStateWeight (mixedRoomData S)) (inputSer S x) ≤
        2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
  have hq1 : q < 1 := hqQ.trans_lt (roomQ_lt_one S)
  have hw := room_weights S
  have hc := room_constants S hqQ
  have hG := fastGraph_snorm_le S h hρ hx hq hq1 (hw.2.1.trans (by norm_num)) hc.1
  obtain ⟨hK, hX⟩ := fastInput_jnorm_le h hρ hx hq hq1 hw.1 hw.2.2.2.2 hc.2.1
  have hX' := hX.trans hc.2.2
  have hγ0 : roomGap (mixedRoomData S) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, coe_roomGap]
    exact (imbalanceGap_pos _).ne'
  have hγ1 : (roomGap (mixedRoomData S) : ℝ≥0∞) ≤ 1 := by exact_mod_cast roomGap_le_one S
  have hH0 : snorm (rightSet S N) w (PowerSeries.coeff 0 (inputSer S x)) ≤
      roomInputTarget (mixedRoomData S) := by
    refine (snorm_inputSer_zero_le h hx w (roomStateWeight (mixedRoomData S))).trans ?_
    calc _ ≤ (((roomGap (mixedRoomData S))⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ((roomGap (mixedRoomData S) : ℝ≥0∞) * roomInputTarget (mixedRoomData S)) :=
          mul_le_mul_of_nonneg_left hX' zero_le
      _ = roomInputTarget (mixedRoomData S) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hγ0, ENNReal.coe_one, one_mul]
  refine ⟨hG, hK, hX', hH0, ?_, ?_⟩
  · exact (snorm_betaSer_le h hx w (roomStateWeight (mixedRoomData S))).trans hX'
  · refine (jnorm_inputSer_le x _ w _).trans ?_
    have hr : (roomStateWeight (mixedRoomData S) : ℝ≥0∞) *
        roomDerivTarget (mixedRoomData S) = roomInputTarget (mixedRoomData S) := by
      rw [← ENNReal.coe_mul, hw.2.2.2.1]
    calc _ ≤ (roomInputTarget (mixedRoomData S) : ℝ≥0∞) +
          (roomStateWeight (mixedRoomData S) : ℝ≥0∞) * roomDerivTarget (mixedRoomData S) := by
          gcongr
      _ = 2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by rw [hr, two_mul]

end Hilbert16.MixedLayers
