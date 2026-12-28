import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # The prepared rules on the reading ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Matching free functions and marks carry the explicit rules down to a
common cut, regardless of the ordering of the two path starts.
Source: `02-flags.tex:286–336,429–487`. -/
theorem ExplicitPath.of_same_before_cut {P Q : FreePath F} {cut : ℝ} (h : ExplicitPath P cut)
    (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (marks : Q.uncappedAnchor = P.uncappedAnchor)
    (startP : P.start ≤ cut) (startQ : Q.start ≤ cut) : ExplicitPath Q cut := by
  let P' : FreePath F := { P with
    start := max P.start Q.start
    anchor_after_start := max_lt P.anchor_after_start (anchor ▸ Q.anchor_after_start)
    ray := fun u past => P.ray u ((le_max_left _ _).trans_lt past)
    freeLog_real := fun u past => P.freeLog_real u ((le_max_left _ _).trans_lt past)
    free_agreement := fun l u past => P.free_agreement l u ((le_max_left _ _).trans_lt past)
    dependent_agreement := fun j u past => P.dependent_agreement j u ((le_max_left _ _).trans_lt past)
    smallest_log := fun u past => P.smallest_log u ((le_max_left _ _).trans_lt past) }
  obtain ⟨S, q, B, tuning, rules, small, dependent, low, column⟩ := h
  have explicit : ExplicitPath P' cut :=
    ⟨S, q, B, tuning, rules, small, dependent,
      fun l u past => low l u ((le_max_left _ _).trans_lt past), column⟩
  exact ExplicitPath.of_same explicit free anchor marks (le_max_right _ _) (max_le startP startQ)

/-- The selected earlier reference pays the explicit rules and the
consecutive floor on the actual reading ray. -/
theorem PreparedBeforeData.readingRules {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : PreparedBeforeData A reserve nonnegative) :
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) ∧ FloorAfterStarts A := by
  constructor
  · intro i
    have oldStart : (P.reference.test i).path.start ≤ (A.test i).workingAnchor - R.backstep := by
      have start := (P.reference.test i).path_backstep
      rw [← (P.reference.test i).geometry_backstep, P.cut] at start
      exact start.trans (sub_le_self _ nonnegative)
    have earlier := (P.explicit i).mono (sub_le_self _ nonnegative)
    exact ExplicitPath.of_same_before_cut earlier (P.freeLog i).symm (P.anchor i).symm (P.marks i).symm
      oldStart (A.test i).path_backstep
  · intro i t past e held
    have after : (A.test i).workingAnchor - R.backstep < t := by rwa [← (A.test i).geometry_backstep]
    have ready := P.floor i t (by rw [P.cut]; linarith)
    exact (ready e held).trans_eq (P.rateAgreement i e.1 after.le)

#print axioms ExplicitPath.of_same_before_cut
#print axioms PreparedBeforeData.readingRules

end Hilbert16.CleanRoom
