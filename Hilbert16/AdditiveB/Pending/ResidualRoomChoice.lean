import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.ResidualRecursion
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
/-! # Arithmetic of the residual room choice -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/- Proof sketch. Unfold `residualRoomFraction`: `κ = min (min (cs D) (cf D)) (1 / (64 g))` with
`g := lateralProfileGrowth D.slow ≥ 1` (`one_le_lateralProfileGrowth`) and `D.slow = S.slow`
(`rfl`). Then `0 < κ ≤ cs, cf ≤ 1/64` and `κ g ≤ 1/64`. With `m := min 1 S.profileRadius > 0`:
`κ m g ≤ m / 64 < min S.profileRadius (1/4)` (case split `le_total 1 S.profileRadius`), and
`κ m ≤ κ m g`. The state/fast/parameter facts are `nlinarith`/`linarith` from `cs, cf ≤ 1/64`,
`κ ≤ 1/64` and positivity of the radii. -/
/-- The numerical facts used to place the residual rooms. -/
theorem residual_room_choice (cs cf : AdditiveBRoomData → ℝ)
    (hcs : ∀ D, 0 < cs D ∧ cs D ≤ 1 / 64) (hcf : ∀ D, 0 < cf D ∧ cf D ≤ 1 / 64) :
    (∀ D, 0 < residualRoomFraction cs cf D) ∧ ∀ S : AdditiveBSpec,
      0 < residualRoomFraction cs cf (additiveBRoomData S) * min 1 S.profileRadius ∧
      residualRoomFraction cs cf (additiveBRoomData S) * min 1 S.profileRadius <
        min S.profileRadius (1 / 4) ∧
      residualRoomFraction cs cf (additiveBRoomData S) * min 1 S.profileRadius *
        lateralProfileGrowth S.slow < min S.profileRadius (1 / 4) ∧
      residualRoomFraction cs cf (additiveBRoomData S) * min 1 S.profileRadius ≤
        cs (additiveBRoomData S) * min 1 S.profileRadius ∧
      0 < cs (additiveBRoomData S) * S.stateRadius ∧
      cs (additiveBRoomData S) * S.stateRadius < S.stateRadius / 8 ∧
      2 * (cs (additiveBRoomData S) * S.stateRadius) ≤ S.stateRadius / 2 ∧
      0 < cf (additiveBRoomData S) * S.profileRadius ∧
      cf (additiveBRoomData S) * S.profileRadius < S.profileRadius / 4 ∧
      cf (additiveBRoomData S) * S.profileRadius ≤ S.profileRadius ∧
      residualRoomFraction cs cf (additiveBRoomData S) * S.profileRadius ≤
        cf (additiveBRoomData S) * S.profileRadius ∧
      residualRoomFraction cs cf (additiveBRoomData S) * S.stateRadius ≤
        cs (additiveBRoomData S) * S.stateRadius ∧
      residualRoomFraction cs cf (additiveBRoomData S) * S.parameterRadius ≤
        S.parameterRadius / 2 := by
  constructor
  · intro D
    unfold residualRoomFraction
    exact lt_min (lt_min (hcs D).1 (hcf D).1)
      (by have := one_le_lateralProfileGrowth D.slow; positivity)
  · intro S
    set D := additiveBRoomData S with hD
    have hDslow : D.slow = S.slow := rfl
    have hgS : 1 ≤ lateralProfileGrowth S.slow := one_le_lateralProfileGrowth S.slow
    have hm : 0 < min 1 S.profileRadius := lt_min one_pos S.profileRadius_positive
    have hκpos : 0 < residualRoomFraction cs cf D := by
      unfold residualRoomFraction
      exact lt_min (lt_min (hcs D).1 (hcf D).1)
        (by have := one_le_lateralProfileGrowth D.slow; positivity)
    have hκg : residualRoomFraction cs cf D ≤ 1 / (64 * lateralProfileGrowth S.slow) := by
      unfold residualRoomFraction
      rw [hDslow]
      exact min_le_right _ _
    have hκcs : residualRoomFraction cs cf D ≤ cs D := by
      unfold residualRoomFraction
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hκcf : residualRoomFraction cs cf D ≤ cf D := by
      unfold residualRoomFraction
      exact (min_le_left _ _).trans (min_le_right _ _)
    set ρ := residualRoomFraction cs cf D * min 1 S.profileRadius with hρ
    have hρpos : 0 < ρ := mul_pos hκpos hm
    have hρcs : ρ ≤ cs D * min 1 S.profileRadius :=
      mul_le_mul_of_nonneg_right hκcs hm.le
    have hρgrowth : ρ * lateralProfileGrowth S.slow ≤ min 1 S.profileRadius / 64 := by
      have h := mul_le_mul_of_nonneg_right hκg hm.le
      have h2 := mul_le_mul_of_nonneg_right h (zero_le_one.trans hgS)
      calc ρ * lateralProfileGrowth S.slow
          ≤ 1 / (64 * lateralProfileGrowth S.slow) * min 1 S.profileRadius *
              lateralProfileGrowth S.slow := h2
        _ = min 1 S.profileRadius / 64 := by field_simp
    have hmin_lt : min 1 S.profileRadius / 64 < min S.profileRadius (1 / 4) := by
      rcases le_total 1 S.profileRadius with h | h
      · rw [min_eq_left h]
        exact lt_min (by linarith) (by norm_num)
      · rw [min_eq_right h]
        exact lt_min (by linarith [S.profileRadius_positive]) (by linarith)
    have hρroom : ρ * lateralProfileGrowth S.slow < min S.profileRadius (1 / 4) :=
      lt_of_le_of_lt hρgrowth hmin_lt
    have hρsmall : ρ < min S.profileRadius (1 / 4) :=
      lt_of_le_of_lt (le_mul_of_one_le_right hρpos.le hgS) hρroom
    have hrpos := S.stateRadius_positive
    have hPpos := S.profileRadius_positive
    have hηpos := S.parameterRadius_positive
    have hcs64 := (hcs D).2
    have hcf64 := (hcf D).2
    have hcspos := (hcs D).1
    have hcfpos := (hcf D).1
    refine ⟨hρpos, hρsmall, hρroom, hρcs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_pos hcspos hrpos
    · have hlt : cs D < 1 / 8 := lt_of_le_of_lt hcs64 (by norm_num)
      calc cs D * S.stateRadius < (1 / 8) * S.stateRadius :=
          mul_lt_mul_of_pos_right hlt hrpos
        _ = S.stateRadius / 8 := by ring
    · have hle : (2 : ℝ) * cs D ≤ 1 / 2 := by linarith
      calc 2 * (cs D * S.stateRadius) = (2 * cs D) * S.stateRadius := by ring
        _ ≤ (1 / 2) * S.stateRadius := mul_le_mul_of_nonneg_right hle hrpos.le
        _ = S.stateRadius / 2 := by ring
    · exact mul_pos hcfpos hPpos
    · have hlt : cf D < 1 / 4 := lt_of_le_of_lt hcf64 (by norm_num)
      calc cf D * S.profileRadius < (1 / 4) * S.profileRadius :=
          mul_lt_mul_of_pos_right hlt hPpos
        _ = S.profileRadius / 4 := by ring
    · have hle : cf D ≤ 1 := hcf64.trans (by norm_num)
      calc cf D * S.profileRadius ≤ (1 : ℝ) * S.profileRadius :=
          mul_le_mul_of_nonneg_right hle hPpos.le
        _ = S.profileRadius := one_mul _
    · exact mul_le_mul_of_nonneg_right hκcf hPpos.le
    · exact mul_le_mul_of_nonneg_right hκcs hrpos.le
    · have hle : residualRoomFraction cs cf D ≤ 1 / 2 :=
        hκcs.trans (hcs64.trans (by norm_num))
      calc residualRoomFraction cs cf D * S.parameterRadius ≤
            (1 / 2) * S.parameterRadius := mul_le_mul_of_nonneg_right hle hηpos.le
        _ = S.parameterRadius / 2 := by ring

end Hilbert16.AdditiveB
