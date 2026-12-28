import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedPathWindowReads
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # The common calibration of a path and its served window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

private theorem freeReference_monotone_closed {P : FreePath F} {l : Fin k}
    (rising : MonotoneOn (P.referenceLog (F.freeNode l)) (Ioi P.start)) :
    MonotoneOn (P.referenceLog (F.freeNode l)) (Ici P.start) := by
  intro v hv u hu le
  change P.start ≤ v at hv
  change P.start ≤ u at hu
  rcases hv.eq_or_lt with same | after
  · subst v
    rcases hu.eq_or_lt with same | later
    · subst u
      exact le_rfl
    · have limit : Tendsto (P.referenceLog (F.freeNode l)) (𝓝[>] P.start)
          (𝓝 (P.referenceLog (F.freeNode l) P.start)) :=
        ((P.referenceLog_smooth _).continuous.tendsto P.start).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto limit ?_
      filter_upwards [Ioo_mem_nhdsGT later] with w hw
      exact rising hw.1 later hw.2.le
  · exact rising after (after.trans_le le) le

/-- An explicit reference has a calibration column at least its start
and at most its current cut. The fixed numerical tuning supplies this
reference calibration before the trial is served.
Source: `02-flags.tex:288–336`. -/
theorem exists_pathCalibrationAt_afterStart {P : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut)
    (started : P.start ≤ cut) (rising : ∀ l, MonotoneOn (P.referenceLog (F.freeNode l)) (Ioi P.start)) :
    ∃ column tuning, P.start ≤ column ∧ PathCalibrationAt P cut column tuning := by
  obtain ⟨A, q, B, tuning, rules, small, marks, low, column⟩ := h
  let c := max (P.anchor - B) P.start
  have startC : P.start ≤ c := le_max_right _ _
  have moved : P.anchor - (P.anchor - c) = c := sub_sub_cancel _ _
  refine ⟨c, tuning, startC, A, q, P.anchor - c, moved, fun l => ?_, small, marks,
    fun l u _ after => freeReference_monotone_closed (rising l) startC (startC.trans after) after, max_le column started⟩
  refine GlobalFreeNodeRule.raiseColumn (rules l) fun r => ?_
  rw [moved]
  rcases le_total (P.anchor - B) P.start with before | after
  · have limit : Tendsto (P.referenceLog (F.freeNode r)) (𝓝[>] P.start)
        (𝓝 (P.referenceLog (F.freeNode r) P.start)) :=
      ((P.referenceLog_smooth _).continuous.tendsto P.start).mono_left nhdsWithin_le_nhds
    rw [show c = P.start from max_eq_right before]
    refine ge_of_tendsto limit ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact low r w hw (before.trans hw.le)
  · rw [show c = P.anchor - B from max_eq_left after]

/-- The selected serving of the left-clipped package has the original
numerical calibration, even when the new ordinary test changes the
backgrounds beyond the identifying column.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57,795–817`. -/
theorem WindowFrameServing.certifiedPathWindow_of_earlier {near : Set (ComplexSpace n)} {order : ℕ}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power s : ℝ} (s0 : 0 < s)
    (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    {R' : PacketRequest m n k b} {A' : ControlledPacketTests F b R' ι}
    {X : WindowFrameTrials C near order A'}
    (S : WindowFrameServing C mark power W X) (i : ι)
    (same : (A'.test i).path = ((testsAtEarlier A tuned s0).test i).path)
    (cut : (A.test i).workingAnchor - R.backstep ≤ (A'.test i).workingAnchor - R'.backstep)
    (explicit : ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep)) :
    CertifiedPathWindow (A.test i) (S.actual.test i) := by
  let P := (A.test i).path
  let Q := (S.actual.test i).path
  have rising (l : Fin k) := Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog P (tuned i).follows l
  obtain ⟨column, tuning, started, old⟩ := exists_pathCalibrationAt_afterStart explicit (A.test i).path_backstep rising
  have clipped := (old.testAtEarlier (A.test i) s0).1
  obtain ⟨sequence, q, B, eq, rules, small, _, _, reached⟩ := clipped
  have later : (A.test i).workingAnchor - R.backstep ≤ (S.actual.test i).workingAnchor - W.backstep := by
    rw [← (S.actual.test i).geometry_backstep]
    exact cut.trans ((X.start_after i).trans (S.started i))
  have anchor : Q.anchor = earlierAnchor (A.test i) s := (S.anchor i).trans (congrArg FreePath.anchor same)
  have free : Q.freeLog = P.freeLog := by
    change (S.actual.test i).path.freeLog = (A.test i).path.freeLog
    rw [S.free_log i, same]
    rfl
  refine ⟨free, anchor.trans_le (earlierAnchor_le (A.test i) s), ?_, column, tuning, old,
    sequence, q, B, ?_, fun l => ?_, small, fun j notFree => ?_, fun l u _ after => ?_, ?_⟩
  · rw [show (S.actual.test i).path.anchor = _ from anchor]
    exact earlierAnchor_close (A.test i) s0
  · change Q.anchor - B = column
    rw [anchor]
    exact eq
  · have oldRule := rules l
    change GlobalFreeNodeRule sequence q ((testsAtEarlier A tuned s0).test i).path B tuning l at oldRule
    rw [← same] at oldRule
    exact GlobalFreeNodeRule.of_same_free (S.free_log i) (S.anchor i)
      (fun r => by rw [S.marks i]; simp [freeMarks]) (S.free_reference i) oldRule
  · rw [S.marks i]
    simp [freeMarks, notFree]
  · change Q.referenceLog (F.freeNode l) column ≤ Q.referenceLog (F.freeNode l) u
    rw [S.free_reference i, same]
    exact freeReference_monotone_closed (rising l) started (started.trans after) after
  · rw [← testAtEarlier_cut (A.test i) s0] at later
    exact reached.trans later

#print axioms exists_pathCalibrationAt_afterStart
#print axioms WindowFrameServing.certifiedPathWindow_of_earlier

end Hilbert16.CleanRoom
