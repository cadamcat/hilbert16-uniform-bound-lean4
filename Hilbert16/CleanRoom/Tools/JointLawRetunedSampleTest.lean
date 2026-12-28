import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedNativeGeometry
import Hilbert16.RequestRooms.AngularRooms
/-! # The shorter native working anchor on the same initial cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

private def requestAtPositiveBackstep (R : PacketRequest m n k b) (step : ℝ) (positive : 0 < step) :
    PacketRequest m n k b :=
  { R with backstep := step, backstep_positive := positive }

/-- Prepare the same numerical cut for a shorter native backstep.
If the old tuning anchor exceeds the shorter working anchor, move it
back by at most the difference of the backsteps. This changes neither
the actual free and ordinary functions nor the retained angular marks.
Source: 02-flags.tex:288–305,581–630,793–834;
03-separation.tex:91–112,142–172; 04-calculus.tex:34–77,695–713. -/
theorem PacketTest.retuneForShorterBackstep (T : PacketTest F n b R)
    (rules : FollowsFreeRules T.path) (step : ℝ) (positive : 0 < step) (shorter : step ≤ R.backstep) :
    ∃ U : PacketTest F n b (requestAtPositiveBackstep R step positive),
      FollowsFreeRules U.path ∧
      (∃ h : T.path.start < U.path.anchor, U.path = T.path.retune U.path.anchor h) ∧
      U.path.freeLog = T.path.freeLog ∧ U.path.referenceLog = T.path.referenceLog ∧
      U.path.referenceBackground = T.path.referenceBackground ∧ U.ordinary = T.ordinary ∧ U.input = T.input ∧
      U.path.anchor ≤ T.path.anchor ∧ T.path.anchor - U.path.anchor ≤ R.backstep - step ∧
      (∀ j, T.path.enteringExceptional j ≤
        (1 + (R.backstep - step) / min 1 (Real.log 2)) * U.path.enteringExceptional j) ∧
      U.workingAnchor = T.workingAnchor - (R.backstep - step) ∧ U.geometry.commonStart = T.geometry.commonStart ∧
      U.geometry.constant = Real.exp (R.backstep - step) *
        (1 + (R.backstep - step) / min 1 (Real.log 2)) * T.geometry.constant ∧
      U.geometry.jetOrder = T.geometry.jetOrder ∧ U.geometry.epsilon = T.geometry.epsilon ∧
      U.geometry.error = T.geometry.error ∧ U.geometry.polylogPower = T.geometry.polylogPower ∧
      U.geometry.bufferPower = T.geometry.bufferPower ∧
      U.geometry.sideWeight = T.geometry.sideWeight ∧ U.geometry.sidePower = T.geometry.sidePower ∧
      U.geometry.sideDefining = T.geometry.sideDefining ∧
      (∀ p, T.InAngularRoomsAt p → U.InAngularRoomsAt p) ∧
      ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain ∧
        (U.geometry.room sign j).good = (T.geometry.room sign j).good ∧
        (U.geometry.room sign j).side = (T.geometry.room sign j).side ∧
        (U.geometry.determination sign j).logarithm = (T.geometry.determination sign j).logarithm ∧
        (U.geometry.determination sign j).background = (T.geometry.determination sign j).background := by
  let working := T.geometry.commonStart + step
  let anchor := min T.path.anchor working
  have later : T.path.start < anchor :=
    lt_min T.path.anchor_after_start (T.path_backstep.trans_lt (by rw [← T.geometry_backstep]; dsimp [working]; linarith))
  have earlier : anchor ≤ T.path.anchor := min_le_left _ _
  have bound : T.path.anchor - anchor ≤ R.backstep - step := by
    have workingLate : T.path.anchor - (R.backstep - step) ≤ working := by
      dsimp [working]
      rw [T.geometry_backstep]
      linarith [T.working_anchor_after_tuning]
    exact sub_le_comm.mp (le_min (by linarith) workingLate)
  obtain ⟨G, defining, constant, start, side, power, angles, error, order, logPower, buffer, inside, rooms⟩ :=
    T.geometry.exists_retuneEarlier anchor later earlier (R.backstep - step) bound
  let U : PacketTest F n b (requestAtPositiveBackstep R step positive) := {
    path := T.path.retune anchor later
    ordinary := T.ordinary
    workingAnchor := working
    working_anchor_after_tuning := min_le_right _ _
    geometry := G
    geometry_order := order.symm ▸ T.geometry_order
    side_weight_guard := side.symm ▸ T.side_weight_guard
    join_epsilon_guard := fun j => (congrFun angles.symm j) ▸ T.join_epsilon_guard j
    full_ordinary_range := fun sign j z hz _ => T.room_ordinary_range (inside sign j hz)
    backstep_room := by
      change T.ordinary.start ≤ working - step
      dsimp [working]
      rw [T.geometry_backstep]
      linarith [T.backstep_room]
    path_backstep := by
      change T.path.start ≤ working - step
      dsimp [working]
      linarith [T.geometry.path_start]
    geometry_backstep := by
      change G.commonStart = working - step
      rw [start]
      dsimp [working]
      ring }
  have working_eq : U.workingAnchor = T.workingAnchor - (R.backstep - step) := by
    change working = _
    dsimp [working]
    rw [T.geometry_backstep]
    ring
  refine ⟨U, rules.retune anchor later, ⟨later, rfl⟩, rfl, rfl, rfl, rfl, rfl, earlier, bound,
    T.path.enteringExceptional_le_retune_mul anchor later earlier (R.backstep - step) bound, working_eq, start, constant,
    order, angles, error, logPower, buffer, side, power, defining, ?_, ?_⟩
  · intro p angular
    change (∀ j, G.epsilon j = p.epsilon j) ∧ G.sideWeight = p.side ∧ _ ∧ _ ∧ _
    refine ⟨fun j => (congrFun angles j).trans (angular.1 j), side.trans angular.2.1, ?_, ?_, ?_⟩
    · intro sign j u past
      have oldPast : (T.geometry.room sign j).start < u :=
        ((T.geometry.common_start sign j).trans start.symm).trans_lt ((G.common_start sign j) ▸ past)
      obtain ⟨upper, width⟩ := angular.2.2.1 sign j u oldPast
      obtain ⟨_, _, _, _, sideEdge, _, sideWidth, upperEdge⟩ := rooms sign j
      have massPositive := G.constant_positive
      have ratio := div_pos T.geometry.constant_positive massPositive
      refine ⟨?_, ?_⟩
      · change (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u
        rw [sideEdge, sideWidth, upperEdge, ← constant]
        nlinarith only [mul_le_mul_of_nonneg_left (show (T.geometry.room sign j).upper u -
          (T.geometry.room sign j).side u ≤ 2 * (T.geometry.room sign j).sideWidth u by linarith only [upper]) ratio.le]
      · change (G.room sign j).sideWidth u ≤ 2 / (G.constant * T.path.rate j u *
          (1 + T.path.referenceLog j u) ^ G.bufferPower)
        rw [sideWidth, ← constant, buffer]
        refine (mul_le_mul_of_nonneg_left width ratio.le).trans_eq ?_
        have rate := T.geometry.rates_positive sign j u oldPast
        have log := T.geometry.reference_positive sign j j u oldPast
        have nonzero : 1 + T.path.referenceLog j u ≠ 0 := by linarith
        field_simp [T.geometry.constant_positive.ne', massPositive.ne', rate.ne', nonzero]
    · change G.sidePower + 2 ≤ G.bufferPower
      rw [power, buffer]
      exact angular.2.2.2.1
    · intro sign j root u past
      have oldPast : (T.geometry.room sign j).start < u :=
        ((T.geometry.common_start sign j).trans start.symm).trans_lt ((G.common_start sign j) ▸ past)
      change -(1 / T.path.rate j u) ≤ (G.room sign j).lower u
      rw [(rooms sign j).2.2.1]
      exact angular.2.2.2.2 sign j root u oldPast
  · intro sign j
    exact ⟨inside sign j, (rooms sign j).2.2.2.1, (rooms sign j).2.2.2.2.1,
      (rooms sign j).1, (rooms sign j).2.1⟩

#print axioms PacketTest.retuneForShorterBackstep

end Hilbert16.CleanRoom.JointGrowth
