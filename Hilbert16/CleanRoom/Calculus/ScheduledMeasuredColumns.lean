import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRateReference
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # The short columns of a scheduled list extension

Use only the active operands of the given occurrences. The admitted
family is common to the old and new list, so its original power,
backstep and rate comparisons suffice for the short columns.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

def ReserveDraft.PreparedListAnswerData.ShortColumnsOn (S : PreparedListAnswerData V Y G)
    (a : S.Answer) (part : Set (Fin v)) {ι : Type} (T : ControlledPacketTests F b (S.admission a) ι)
    (floor : ℝ) : Prop :=
  let A := T.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
  ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)), range index ⊆ part →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ∃ J : OwnEstimates ((S.working a).select index) A (fun e => Y (index e)),
        (∀ e, floor ≤ (J.bounds e).sourcePrecision) ∧
        ListReplyWithinAt ((S.working a).select index) A (fun e => Y (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) J

namespace ListRule

variable (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

theorem nonnegativePrecision : rule.ReplyWithPrecision (fun _ _ _ _ => (0, 0)) := by
  intro u W ι A angular carried Q side ceiling E
  obtain ⟨src, lift, read⟩ := rule.reply (W := W) A angular carried Q side ceiling E
  refine ⟨src, lift, ?_⟩
  intro L B pick same far aligned meets G' growth price asks cutoffs cuts domains _ _ _
  obtain ⟨H, M, rates, rest⟩ := read L B pick same far aligned meets G' growth price asks cutoffs cuts domains
  refine ⟨H, M, rates, ⟨M.bounds.sourcePrecision_positive.le, M.bounds.joinPrecision_positive.le⟩, ?_⟩
  cases h : rule.backgrounds <;> simp only [h] at rest <;> exact rest

set_option maxHeartbeats 4500000 in
theorem shortColumnsOn_extend {precision : rule.ReplyPrecision} (reply : rule.ReplyWithPrecision precision)
    (a : ScheduledLongAnswer S w) (part : Set (Fin w))
    {ι : Type} (T : ControlledPacketTests F b (S.admission a.inner) ι) (angular : T.InAngularRooms)
    (carried : V.carrier.Carries T)
    {floor next : ℝ}
    (old : S.ShortColumnsOn a.inner (rule.reads place part)
      (rateGapInput T ⟨[]⟩ CommonFar.nil
        (ordinaryRoomGrowth_nil_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T))) floor)
    (lower : ∀ e ∈ part, next ≤ (rule.scheduledPrecision a.inner precision (place e) (a.items e)
      (fun _ => floor) (fun _ => 0)).1) :
    (rule.extendScheduledData S place).ShortColumnsOn a part T next := by
  intro u index on active seed lifts δ hδ
  have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
  let fit := refines_replyReference (S.working a.inner).controls (S.reserve_nonnegative a.inner)
  let A := T.weaken fit rfl
  have regular := ordinaryRoomGrowth_nil_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
  let B := rateGapInput T ⟨[]⟩ CommonFar.nil regular
  let input := B.weaken fit rfl
  have readRegular : OrdinaryRoomGrowth A.test ⟨[]⟩ :=
    ordinaryRoomGrowth_nil_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  have held : V.carrier.Carries input := CarriedFamily.weaken
    (show V.carrier.Carries B from ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩)
    fit (fun _ => rfl)
  obtain ⟨J, paid, within⟩ :=
    rule.measuredReply S (precision := precision) (@reply) (fun _ => floor) (fun _ => 0) a.inner
      (fun e => place (index e)) (fun e => a.items (index e)) (fun e => (single e).1)
      (fun e => (single e).2.2) (S.on_subset _ _ _ (ListRule.reads_index index) on.1)
      input (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular) held
      (rateGapInput_rates T CommonFar.nil regular)
      (width := (S.working a.inner).controls.safeIntervalLength / 3)
      (by
        intro t selected serves subset chosen align tolerance positive
        have reads : range selected ⊆ rule.reads place part := by
          intro x hx
          obtain ⟨e, o, eq⟩ := subset hx
          exact ⟨index e, active (mem_range_self e), o, eq⟩
        obtain ⟨estimates, source, short⟩ := old selected serves reads chosen align tolerance positive
        exact ⟨estimates, fun e => ⟨source e, (estimates.bounds e).joinPrecision_positive.le⟩, short⟩)
      seed lifts _ (fun e => rule.scheduledCuts_chosen S a.inner (a.items (index e)) (place (index e)) _ _ _) δ hδ
  let W : ListRequest m n k (u + 1) b := ⟨(S.working a.inner).controls, fun e => a.items (index e)⟩
  exact ⟨namedEstimates (W := W) (A := A) (rates := CommonFar.nil) (growth := readRegular) J,
    fun e => (lower (index e) (active (mem_range_self e))).trans (paid e).1,
    ListReplyWithinAt.of_rates (W := W) (A := A) (rates := CommonFar.nil) (growth := readRegular) within⟩

#print axioms nonnegativePrecision
#print axioms shortColumnsOn_extend

end ListRule

end Hilbert16.CleanRoom.JointGrowth
