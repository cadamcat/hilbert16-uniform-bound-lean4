import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # The common calibration of a path and its served window -/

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

end Hilbert16.CleanRoom
