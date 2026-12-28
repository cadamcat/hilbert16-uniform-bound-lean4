import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredColumns
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRateReference
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The short windows and power of a scheduled list extension

After the cuts have been chosen, compute at the original reference
power. The same choice supplies the short columns and the lower bound
on their source precision for the prescribed finite class.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

set_option maxHeartbeats 2400000 in
theorem scheduledShortWindows (short : S.ShortWindows) : (rule.extendScheduledData S place).ShortWindows where
  fits a := short.fits a.inner
  orders a := short.orders a.inner
  reply a u index on ι T angular carried seed lifts δ hδ := by
    have regular := ordinaryRoomGrowth_nil_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
    let B := rateGapInput T ⟨[]⟩ CommonFar.nil regular
    have old : S.ShortColumnsOn a.inner (rule.reads place univ) B 0 := by
      intro t selected serves _ chosen align tolerance positive
      obtain ⟨J, read⟩ := short.reply a.inner selected serves ι B angular
        ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ chosen align tolerance positive
      exact ⟨J, fun e => (J.bounds e).sourcePrecision_positive.le, read⟩
    have columns : (rule.extendScheduledData S place).ShortColumnsOn a univ T 0 := rule.shortColumnsOn_extend S place (precision := fun _ _ _ _ => (0, 0))
      (rule.nonnegativePrecision) a univ T angular carried (next := 0) old (by
        intro e _
        cases place e <;> exact le_rfl)
    obtain ⟨J, _, read⟩ := columns index on (subset_univ _) seed lifts δ hδ
    exact ⟨J, read⟩

set_option maxHeartbeats 2400000 in
theorem scheduledRepliesAtControls {precision : rule.ReplyPrecision} (reply : rule.ReplyWithPrecision precision)
    (a : ScheduledLongAnswer S w) (part : Set (Fin w))
    {family : ScheduledFamilyBounds m} {controls : ScheduledReplyControls V}
    (paid : S.RepliesAtControls a.inner (rule.reads place part) family controls)
    (next : ℝ) (positive : 0 < next)
    (lower : ∀ e ∈ part, next ≤ (rule.scheduledPrecision a.inner precision (place e) (a.items e)
      (fun _ => controls.sourcePrecision) (fun _ => 0)).1) :
    (rule.extendScheduledData S place).RepliesAtControls a part family
      { controls with sourcePrecision := next, sourcePrecision_positive := positive } := by
  intro u index on active ι T within angular carried A seed lifts δ hδ
  have regular := ordinaryRoomGrowth_nil_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
  let B := rateGapInput T ⟨[]⟩ CommonFar.nil regular
  have old : S.ShortColumnsOn a.inner (rule.reads place part) B controls.sourcePrecision := by
    intro t selected serves reads chosen align tolerance positive
    exact paid selected serves reads ι B (within.rates regular) angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ chosen align tolerance positive
  have columns : (rule.extendScheduledData S place).ShortColumnsOn a part T next := rule.shortColumnsOn_extend S place (precision := precision) (@reply) a part T angular
    (V.carries_of_atPower controls.power_gt_two controls.power_le carried) old lower
  exact columns index on active seed lifts δ hδ

#print axioms scheduledShortWindows
#print axioms scheduledRepliesAtControls

end Hilbert16.CleanRoom.JointGrowth.ListRule
