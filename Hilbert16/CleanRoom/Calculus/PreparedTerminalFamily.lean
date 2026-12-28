import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LoweredFamily
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeNextFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.PreparedTerminalFringe
import Hilbert16.CleanRoom.Calculus.PreparedTrialRates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalRejoinPlan
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared comparison family at a terminal join
Source: 02-flags.tex:581–619,636–697; 04-calculus.tex:46–77,795–812,971–996.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {R : PacketRequest m n k b} {ι : Type}

/-- Move the two terminal good collars in a fixed ratio. The reading family
keeps the independent inputs, and the longer preparation makes its selected
reference ready at the reserved earlier cut. -/
theorem PreparedBeforeData.exists_terminalWindowFamily {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} (reserve0 : 0 ≤ reserve) {nonnegative : 0 ≤ reserve + 2}
    (earlier : PreparedBeforeData A (reserve + 2) nonnegative)
    (shape : LeftSlack.BlockShape F) (admitted : WindowAdmittedFamily branch A)
    (unretained : ∀ j : Fin m, j.val + 1 = m → j ∉ R.retainedJoins) :
    ∃ (H : RateThreshold m) (B : ControlledPacketTests F b R ι), CommonFar A H ∧
      WindowAdmittedFamily branch B ∧ (SlowForward A → SlowForward B) ∧ (∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower) ∧
      B.threshold = A.threshold ∧ (∀ i, KeepsMember A i (B.test i)) ∧
      (∀ i t, (A.test i).workingAnchor - R.backstep ≤ t → H.Ready (A.test i).path t →
        (B.test i).workingAnchor - R.backstep ≤ t) ∧
      ∃ prepared : PreparedBeforeData B reserve reserve0, prepared.RetainsFringe ∧
        ∀ i (j : Fin m), j.val + 1 = m → j ∉ R.retainedJoins ∧
          8 * (B.test i).geometry.epsilon j = (prepared.reference.test i).geometry.epsilon j := by
  classical
  let shorter := earlier.smallerReserve reserve0 (le_add_of_nonneg_right (by norm_num))
  rcases isEmpty_or_nonempty ι with empty | ⟨⟨i₀⟩⟩
  · exact ⟨⟨[]⟩, A, fun _ h => (List.not_mem_nil h).elim, admitted, id, fun _ => rfl, rfl, KeepsMember.refl A,
      fun _ _ h _ => h, shorter, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨angular, controlled, references, free, explicit, floor⟩ := admitted
  have paramsA := angular
  obtain ⟨angles, _, angleA⟩ := paramsA
  obtain ⟨anglesE, _, angleE⟩ := shorter.angular
  let j := (A.test i₀).path.smallestNode
  have terminal : j.val + 1 = m := (A.test i₀).path.smallest_last
  let εE := min (angles.epsilon j) (anglesE.epsilon j) / 8
  let ε := εE / 8
  have angle0 : 0 < angles.epsilon j := (angleA i₀).1 j ▸ (A.test i₀).geometry.epsilon_positive j
  have earlier0 : 0 < anglesE.epsilon j :=
    (angleE i₀).1 j ▸ (shorter.reference.test i₀).geometry.epsilon_positive j
  have εE0 : 0 < εE := div_pos (lt_min angle0 earlier0) (by norm_num)
  have ε0 : 0 < ε := div_pos εE0 (by norm_num)
  have smallAngle (i : ι) : 4 * ε ≤ (A.test i).geometry.epsilon j := by
    rw [(angleA i).1 j]
    dsimp [ε, εE]
    linarith only [min_le_left (angles.epsilon j) (anglesE.epsilon j), angle0]
  have smallEarlier (i : ι) : 4 * εE ≤ (shorter.reference.test i).geometry.epsilon j := by
    rw [(angleE i).1 j]
    dsimp [εE]
    linarith only [min_le_right (angles.epsilon j) (anglesE.epsilon j), earlier0]
  obtain ⟨gate, common, rejoin⟩ := exists_terminalRejoinPlan A angular terminal ε0 smallAngle
  obtain ⟨gateE, commonE, rejoinE⟩ :=
    exists_terminalRejoinPlan shorter.reference shorter.angular terminal εE0 smallEarlier
  have stepShort : reserve <
      (R.withBackstep (R.backstep + (reserve + 2)) (le_add_of_nonneg_right nonnegative)).backstep := by
    change reserve < R.backstep + (reserve + 2)
    linarith [R.backstep_positive]
  have interval (i : ι) : (earlier.reference.test i).geometry.commonStart + reserve +
      LeftSlack.margin (R.withBackstep (R.backstep + (reserve + 2)) (le_add_of_nonneg_right nonnegative)) reserve <
      (A.test i).workingAnchor - R.backstep := by
    rw [earlier.cut]
    linarith only [LeftSlack.margin_le_one
      (R := R.withBackstep (R.backstep + (reserve + 2)) (le_add_of_nonneg_right nonnegative)) (c := reserve)]
  obtain ⟨gateShift, commonShift, earlierReady⟩ :=
    ready_before_workingCut_of_prepared A earlier.reference shape reserve0 stepShort interval earlier.floor
      (fun i e _ => earlier.rateAgreement i e) gateE (show CommonFar earlier.reference gateE from commonE)
  have commonAll : CommonFar A ⟨gate.comparisons ++ gateShift.comparisons⟩ := common.append commonShift
  obtain ⟨H, commonH, first⟩ := commonAll.first_persistent_column
  choose s starts _ firstAt persist using first
  have atStart (i : ι) := (RateThreshold.ready_append gate gateShift).mp (persist i (s i) le_rfl).2
  obtain ⟨D, rooms, cut, anglesB, used, _, keptB, errB⟩ :=
    rejoin s starts (fun i => (atStart i).1)
  let c (i : ι) := s i - reserve
  have startsE (i : ι) : (shorter.reference.test i).workingAnchor -
      (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)).backstep ≤ c i := by
    rw [← (shorter.reference.test i).geometry_backstep, shorter.cut]
    exact sub_le_sub_right (starts i) _
  obtain ⟨E, roomsE, cutE, anglesC, _, usedE, keptE, errE⟩ :=
    rejoinE c startsE (fun i => earlierReady i (s i) (starts i) (atStart i).2)
  let B := D.family
  let C := E.family
  have later (i : ι) : (A.test i).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - R.backstep :=
    sub_le_sub_right (D.later i) R.backstep
  have anchor (i : ι) : (C.test i).workingAnchor = (B.test i).workingAnchor := by
    have e := cutE i
    change (C.test i).workingAnchor - (R.backstep + reserve) = s i - reserve at e
    linarith only [e, cut i]
  have afterRef (i : ι) : (shorter.reference.test i).geometry.commonStart ≤ (C.test i).geometry.commonStart := by
    rw [(C.test i).geometry_backstep, cutE i, (shorter.reference.test i).geometry_backstep]
    exact startsE i
  let prepared : PreparedBeforeData B reserve reserve0 := {
    reference := C
    angular := roomsE
    sidePower := fun i => (E.power i).trans ((shorter.sidePower i).trans (D.power i).symm)
    workingAnchor := anchor
    freeLog := shorter.freeLog
    anchor := shorter.anchor
    marks := shorter.marks
    backgrounds := fun i _ past => shorter.backgrounds i ((later i).trans_lt past)
    usable := fun i sign l z usable => by
      have after := (B.test i).cut_lt_re_of_mem_room usable.1
      rw [cut i] at after
      exact usedE i sign l z (shorter.usable i sign l (used i sign l usable))
        ((sub_le_self _ reserve0).trans_lt after)
    retainedJoin := by
      intro i l held
      have other : l ≠ j := fun eq => unretained j terminal (eq ▸ held)
      obtain ⟨oldAngle, old⟩ := shorter.retainedJoin i l held
      obtain ⟨angleE, sameE⟩ := keptE i l other
      obtain ⟨angleB, sameB⟩ := keptB i l other
      refine ⟨angleE.trans (oldAngle.trans angleB.symm), fun sign t past => ?_⟩
      obtain ⟨g, w⟩ := old sign t ((later i).trans past)
      exact ⟨(congrFun (sameE sign).1 t).trans (g.trans (congrFun (sameB sign).1 t).symm),
        (congrFun (sameE sign).2 t).trans (w.trans (congrFun (sameB sign).2 t).symm)⟩
    explicit := fun i => (shorter.explicit i).mono (sub_le_sub_right (later i) _)
    floor := fun i t past => shorter.floor i t ((afterRef i).trans_lt past) }
  refine ⟨H, B, commonH, ?_, ?_, D.power, rfl, ?_, ?_, prepared,
    prepared.retainsFringe_of_terminal ?_, ?_⟩
  · refine ⟨rooms, ?_, ?_, ?_, ?_, ?_⟩
    · exact controlled.map fun h =>
        let h' := h.mono later
        { h' with comparison := fun i sign band l u v hz past =>
            h'.comparison i sign band l u v (D.inside i sign band hz) past }
    · exact fun i t cut inside => references i t ((later i).trans cut) inside
    · exact fun i t cut => free i t ((later i).trans cut)
    · exact fun i => (explicit i).mono (later i)
    · intro i t past
      apply floor i t
      rw [(A.test i).geometry_backstep]
      rw [(B.test i).geometry_backstep] at past
      exact (later i).trans_lt past
  · rintro ⟨small, slow⟩
    exact ⟨small, fun i l a pos high t cut => slow i l a pos high t ((later i).trans cut)⟩
  · intro i
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, B.free_rules i, rfl, later i,
      fun sign l _ hz => ⟨sign, l, D.inside i sign l hz⟩⟩
  · intro i t past ready
    rw [cut i]
    exact firstAt i t past ready
  · intro i sign l isLast z fringe
    have eq : l = j := Fin.ext (by omega)
    subst l
    have past := (B.test i).cut_lt_re_of_mem_room fringe.1
    rw [cut i] at past
    have angle : 2 * (B.test i).geometry.epsilon j < (prepared.reference.test i).geometry.epsilon j := by
      change 2 * (D.geometry i).epsilon j < (E.geometry i).epsilon j
      rw [anglesB i, anglesC i]
      dsimp [ε]
      linarith
    exact prepared.terminalFringe_of_smallerAngle terminal angle (errB i z.re past).le
      (errE i z.re ((sub_le_self _ reserve0).trans_lt past)) fringe
  · intro i l last
    have eq : l = j := Fin.ext (by omega)
    subst l
    refine ⟨unretained j last, ?_⟩
    change 8 * (D.geometry i).epsilon j = (E.geometry i).epsilon j
    rw [anglesB i, anglesC i]
    dsimp [ε]
    ring

/-- The selected terminal rejoin preserves whole-forward decay when supplied. -/
theorem PreparedBeforeData.exists_terminalFamily {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} (reserve0 : 0 ≤ reserve) {nonnegative : 0 ≤ reserve + 2}
    (earlier : PreparedBeforeData A (reserve + 2) nonnegative)
    (shape : LeftSlack.BlockShape F) (admitted : AdmittedFamily branch A)
    (unretained : ∀ j : Fin m, j.val + 1 = m → j ∉ R.retainedJoins) :
    ∃ (H : RateThreshold m) (B : ControlledPacketTests F b R ι), CommonFar A H ∧
      AdmittedFamily branch B ∧ (∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower) ∧
      B.threshold = A.threshold ∧ (∀ i, KeepsMember A i (B.test i)) ∧
      (∀ i t, (A.test i).workingAnchor - R.backstep ≤ t → H.Ready (A.test i).path t →
        (B.test i).workingAnchor - R.backstep ≤ t) ∧
      ∃ prepared : PreparedBeforeData B reserve reserve0, prepared.RetainsFringe ∧
        ∀ i (j : Fin m), j.val + 1 = m → j ∉ R.retainedJoins ∧
          8 * (B.test i).geometry.epsilon j = (prepared.reference.test i).geometry.epsilon j := by
  obtain ⟨H, B, common, window, carriesSlow, powers, thresholds, members, starts, prepared, fringe, angles⟩ :=
    earlier.exists_terminalWindowFamily reserve0 shape admitted.window unretained
  exact ⟨H, B, common, window.withSlow (carriesSlow admitted.2.2.2.2.2.2.1),
    powers, thresholds, members, starts, prepared, fringe, angles⟩

#print axioms PreparedBeforeData.exists_terminalWindowFamily
#print axioms PreparedBeforeData.exists_terminalFamily

end Hilbert16.CleanRoom
