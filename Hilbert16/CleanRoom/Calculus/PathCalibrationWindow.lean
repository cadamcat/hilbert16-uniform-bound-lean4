import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
/-! # The same numerical tuning on an earlier reading window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The actual calibration column and numerical tuning of an explicit
path are recorded separately from the anchor used to read its jets.
Source: `02-flags.tex:288–336`. -/
def PathCalibrationAt (P : FreePath F) (cut column : ℝ) (tuning : Fin k → ℝ) : Prop :=
  ∃ (A : FlagSequence F) (q : ℕ) (B : ℝ), P.anchor - B = column ∧
    (∀ l, GlobalFreeNodeRule A q P B tuning l) ∧ (∀ l, F.SmallTuning (tuning l)) ∧
    (∀ i, i ∉ Set.range F.freeNode → P.uncappedAnchor i = none) ∧
    (∀ (l : Fin k) (u : ℝ), P.start < u → column ≤ u →
      P.referenceLog (F.freeNode l) column ≤ P.referenceLog (F.freeNode l) u) ∧ column ≤ cut

/-- Every explicit path has a numerical calibration down to its cut. -/
theorem exists_pathCalibrationAt {P : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut) :
    ∃ column tuning, PathCalibrationAt P cut column tuning := by
  obtain ⟨A, q, B, tuning, rules, small, marks, rising, reached⟩ := h
  exact ⟨P.anchor - B, tuning, A, q, B, rfl, rules, small, marks, rising, reached⟩

/-- The same free rules still hold with the same numerical tuning and
at the same calibration column when read about another admissible anchor.
Source: `02-flags.tex:288–336,429–487`. -/
theorem PathCalibrationAt.earlier {P : FreePath F} {cut column : ℝ} {tuning : Fin k → ℝ}
    (h : PathCalibrationAt P cut column tuning) {a : ℝ} (late : P.start < a) :
    PathCalibrationAt (earlierPath P late) cut column tuning := by
  obtain ⟨A, q, B, columnAt, rules, small, marks, rising, reached⟩ := h
  refine ⟨columnSequence A q P late, q, B + (a - P.anchor), ?_, fun l => ?_, small, ?_, rising, reached⟩
  · change a - (B + (a - P.anchor)) = column
    linarith
  · exact globalFreeNodeRule_earlier (rules l) late (columnSequence A q P late) q
      (fun r => columnSequence_scale A q P late _) (fun i d child => columnSequence_capOwner A q P late i d child)
  · intro i notFree
    change (P.uncappedAnchor i).map _ = none
    simp [marks i notFree]

/-- Clipping a path window to a fixed distance after the cut retains
its actual tuning, free logarithms and calibration. The shift of the
window is at most the backstep of its input request.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57`. -/
theorem PathCalibrationAt.testAtEarlier (T : PacketTest F n b R) {s column : ℝ} (s0 : 0 < s)
    {tuning : Fin k → ℝ} (h : PathCalibrationAt T.path (T.workingAnchor - R.backstep) column tuning) :
    let V := testAtEarlier T s0
    PathCalibrationAt V.path (V.workingAnchor - (JointGrowth.withBackstep R s s0).backstep) column tuning ∧
      V.path.freeLog = T.path.freeLog ∧ V.path.anchor = min T.path.anchor (T.workingAnchor - R.backstep + s) ∧
      |V.path.anchor - T.path.anchor| ≤ R.backstep := by
  dsimp only
  rw [testAtEarlier_cut]
  exact ⟨h.earlier (earlierAnchor_late T s0), rfl, rfl, earlierAnchor_near T s0⟩

#print axioms exists_pathCalibrationAt
#print axioms PathCalibrationAt.earlier
#print axioms PathCalibrationAt.testAtEarlier

end Hilbert16.CleanRoom
