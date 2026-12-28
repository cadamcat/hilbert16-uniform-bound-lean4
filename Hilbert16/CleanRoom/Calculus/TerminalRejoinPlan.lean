import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinAfter
import Hilbert16.CleanRoom.Calculus.EnteringRejoinReady
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedTrials
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
/-! # The selected terminal geometry at ready starts
Source: 02-flags.tex:581–619,636–697; 04-calculus.tex:46–77,795–812.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- One numerical gate permits a smaller prescribed terminal angle from
each ready cut. All usable points past that cut remain usable, since moving
the last good collar changes no entering boundary. -/
theorem exists_terminalRejoinPlan (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    {j : Fin m} (last : j.val + 1 = m) {ε : ℝ} (ε0 : 0 < ε)
    (smallAngle : ∀ i, 4 * ε ≤ (A.test i).geometry.epsilon j) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ start : ι → ℝ,
      (∀ i, (A.test i).workingAnchor - R.backstep ≤ start i) →
      (∀ i, gate.Ready (A.test i).path (start i)) →
      ∃ D : RejoinedTrialData A, D.family.InAngularRooms ∧
        (∀ i, (D.family.test i).workingAnchor - R.backstep = start i) ∧
        (∀ i, (D.geometry i).epsilon j = ε) ∧
        (∀ i sign l, usablePacketBand (D.family.test i) sign l ⊆ usablePacketBand (A.test i) sign l) ∧
        (∀ i sign l z, z ∈ usablePacketBand (A.test i) sign l → start i < z.re →
          z ∈ usablePacketBand (D.family.test i) sign l) ∧
        (∀ i l, l ≠ j → (D.geometry i).epsilon l = (A.test i).geometry.epsilon l ∧
          ∀ sign, ((D.geometry i).room sign l).good = ((A.test i).geometry.room sign l).good ∧
            ((D.geometry i).room sign l).collarWidth = ((A.test i).geometry.room sign l).collarWidth) ∧
        ∀ i t, start i < t → (D.geometry i).error.value t < 1 := by
  obtain ⟨K, rates, growth⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let numerical := rateGapInput A K rates growth
  obtain ⟨gate, common, U, pays⟩ :=
    controlledFamily_rejoin_ready_from numerical angular (rateGapInput_rates A rates growth) j ε0
  obtain ⟨clock, commonClock, afterClock⟩ := exists_commonFar_clock A U
  let all : RateThreshold m := ⟨gate.comparisons ++ clock.comparisons⟩
  have commonAll : CommonFar A all := common.append commonClock
  obtain ⟨H, commonH, persist⟩ := commonAll.persistent_logarithm_threshold
  refine ⟨H, commonH, fun start beyond ready => ?_⟩
  have oldStart (i : ι) : (A.test i).geometry.commonStart ≤ start i :=
    (A.test i).geometry_backstep.trans_le (beyond i)
  have both (i : ι) (t : ℝ) (past : start i ≤ t) :=
    (RateThreshold.ready_append gate clock).mp (persist i (start i) (beyond i) (ready i) t past).2
  have data (i : ι) (t : ℝ) (past : start i < t) :=
    pays i (start i) (oldStart i) (both i (start i) le_rfl).1 t past.le
      ((oldStart i).trans_lt past) (afterClock i t ((beyond i).trans_lt past) (both i t past.le).2)
  obtain ⟨D, rooms, sides, errors, lowers, kept, moved⟩ :=
    exists_rejoined_trials_from A angular j ε0 smallAngle start start oldStart
      (fun _ => le_rfl) (fun i => Or.inr ⟨last, A.free_rules i⟩)
      (fun i t ht => (data i t ht).1) (fun i t ht => (data i t ht).2.1)
      (fun i sign t ht => (data i t ht).2.2.1 sign) (fun i sign t ht => (data i t ht).2.2.2 sign)
  have cut (i : ι) : (D.family.test i).workingAnchor - R.backstep = start i :=
    (D.family.test i).geometry_backstep.symm.trans (moved i).1
  refine ⟨D, rooms, cut, fun i => (moved i).2.1, ?_, ?_, kept, ?_⟩
  · intro i sign l z usable
    have low := usable.2
    change signedHeight sign z ≤ ((D.geometry i).room sign l).side z.re at low
    rw [sides i sign l] at low
    exact ⟨D.inside i sign l usable.1, low⟩
  · intro i sign l z usable past
    let B := (D.geometry i).room sign l
    have startB : B.start < z.re := by
      change ((D.geometry i).room sign l).start < z.re
      rwa [(D.geometry i).common_start, (moved i).1]
    have low : B.lower z.re < signedHeight sign z := by
      change ((D.geometry i).room sign l).lower z.re < signedHeight sign z
      rw [lowers i sign l (by have := l.isLt; omega)]
      exact usable.1.2.1
    have side : signedHeight sign z ≤ B.side z.re := by
      change signedHeight sign z ≤ ((D.geometry i).room sign l).side z.re
      rw [sides i sign l]
      exact usable.2
    have up : B.side z.re < B.upper z.re := (lt_add_of_pos_right _ (B.side_positive z.re startB)).trans
      (B.ordered z.re startB).2.2
    exact ⟨⟨startB, low, side.trans_lt up⟩, side⟩
  · intro i t past
    have expBound : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
    rw [errors i]
    change Real.exp 2 * (A.test i).geometry.error.value t < 1
    exact (mul_le_mul expBound (data i t past).1
      ((A.test i).geometry.error.nonnegative _) (by norm_num : (0 : ℝ) ≤ 9)).trans_lt (by norm_num)

#print axioms exists_terminalRejoinPlan

end Hilbert16.CleanRoom
