import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.ServedPathCalibration
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # Calibration when only the free functions of the clipped path are retained -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint JointGrowth
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R W : PacketRequest m n k b}

/-- The selected output keeps the original tuning at its calibration
column when its free data are those of the clipped window.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57,795–817`. -/
theorem CertifiedPathWindow.of_clippedFreeData (T : PacketTest F n b W) (U : PacketTest F n b R)
    {s : ℝ} (s0 : 0 < s) (explicit : ExplicitRulesTo T.path (T.workingAnchor - W.backstep))
    (cut : T.workingAnchor - W.backstep ≤ U.workingAnchor - R.backstep)
    (free : U.path.freeLog = (testAtEarlier T s0).path.freeLog)
    (anchor : U.path.anchor = (testAtEarlier T s0).path.anchor)
    (marks : U.path.uncappedAnchor = freeMarks (testAtEarlier T s0).path)
    (refs : ∀ l, U.path.referenceLog (F.freeNode l) = (testAtEarlier T s0).path.referenceLog (F.freeNode l)) :
    CertifiedPathWindow T U := by
  have rising (l : Fin k) := Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog T.path explicit.tuned.follows l
  obtain ⟨column, tuning, started, old⟩ := exists_pathCalibrationAt_afterStart explicit T.path_backstep rising
  obtain ⟨A, q, B, eq, rules, small, _, _, reached⟩ := (old.testAtEarlier T s0).1
  have later : (testAtEarlier T s0).workingAnchor - (JointGrowth.withBackstep W s s0).backstep ≤
      U.workingAnchor - R.backstep := by rwa [testAtEarlier_cut]
  refine ⟨free, anchor.trans_le (earlierAnchor_le T s), ?_, column, tuning, old,
    A, q, B, ?_, fun l => ?_, small, fun j notFree => ?_, fun l v _ after => ?_, reached.trans later⟩
  · rw [anchor]
    exact earlierAnchor_close T s0
  · rwa [anchor]
  · exact GlobalFreeNodeRule.of_same_free free anchor (fun r => by rw [marks]; simp [freeMarks]) refs (rules l)
  · rw [marks]
    simp [freeMarks, notFree]
  · rw [refs]
    change T.path.referenceLog (F.freeNode l) column ≤ T.path.referenceLog (F.freeNode l) v
    obtain ⟨_, _, _, _, _, _, _, low, _⟩ := old
    by_cases past : T.path.start < v
    · exact low l v past after
    · have eq : v = column := le_antisymm ((le_of_not_gt past).trans started) after
      rw [eq]

#print axioms CertifiedPathWindow.of_clippedFreeData

end Hilbert16.CleanRoom
