import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedListExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The scheduled reply data of an extended list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g)

/-- An answer of the longer list: an answer of the old list with the demands of each member. -/
structure _root_.Hilbert16.CleanRoom.JointGrowth.ScheduledLongAnswer {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswerData V Y G) (w : ℕ) where
  inner : S.Answer
  items : Fin w → PacketRequest m n k b

/-- A rule extends the answered requests of a list by the scalar which it computes, keeping the reserve of the original answer.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–354,356–432`. -/
def extendScheduledData (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v)) :
    PreparedListAnswerData V (fun e => extendedList Y Z (place e)) (fun e => extendedGrowth G g (place e)) where
  Answer := ScheduledLongAnswer S w
  working A := ⟨(S.working A.inner).controls, A.items⟩
  On A P := S.On A.inner (rule.reads place P) ∧ ∀ e ∈ P,
    (listRule_zero rule).PaidAtAnswer S A.inner (A.items e) (place e) ∧ rule.ScheduledFitted S A.inner (place e) (A.items e) ∧
      (listRule_zero rule).ControlledAtAnswer S A.inner (place e) (A.items e)
  on_subset A P P' sub on := ⟨S.on_subset _ _ _ (reads_mono sub) on.1, fun e he => on.2 e (sub he)⟩
  cuts A e on := rule.scheduledCuts S A.inner (A.items e) (place e) (S.on_subset _ _ _ (reads_self e) on.1)
    (on.2 e rfl).1 (on.2 e rfl).2.1
  cuts_canonical A e on := rule.scheduledCuts_canonical S A.inner (A.items e) (place e) _ _ _
  ordinary A e on t here := by
    have read (o) : t ∈ (Y (rule.member (place e) o)).core.ordinaryDomain :=
      S.ordinary A.inner _ (S.on_subset _ _ _ (singleton_subset_iff.mpr (reads_self (rule := rule) (place := place) e
        ⟨o, rfl⟩)) on.1) t here
    rcases h : place e with _ | x
    · rw [h] at read
      exact rule.ordinary t read
    · rw [h] at read
      exact read rule.top
  fits A e on := by
    obtain ⟨own, closed, -⟩ := on.2 e rfl
    have single : ∀ x, place e = some x → S.On A.inner {x} := fun x h =>
      S.on_subset _ _ _ (singleton_subset_iff.mpr (mem_reads (rule := rule) (P := {e}) rfl h rule.top)) on.1
    refine ⟨?_, ?_, ?_⟩
    · change FitsAll (extendedList Y Z (place e)).core (S.working A.inner).controls.ordinary
        ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at closed
        exact closed.2.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
      · rw [h] at own
        exact FitsAll.demands (S := (S.working A.inner).member x) (S.fits A.inner x (single x h)).1 subset_rfl own.1
          own.2.2.2.1 own.2.2.2.2.2.2.1
    · change BackgroundRoomFits (extendedList Y Z (place e)).core
        (PacketRequest.empty (S.working A.inner).controls.ordinary) ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at own
        have top : S.On A.inner {rule.member none rule.top} :=
          S.on_subset _ _ _ (singleton_subset_iff.mpr (mem_reads (rule := rule) (P := {e}) rfl h rule.top)) on.1
        have ref : (A.items e).Refines ((S.working A.inner).member (rule.operand rule.top)) :=
          (rule.need_pays _ _).refines.trans (own rule.top)
        exact BackgroundRoomFits.ofAtlas (sameAtlas (Y (rule.operand rule.top)) Z)
          (BackgroundRoomFits.demands (S.fits A.inner _ top).2.1 subset_rfl (fun u hu => ref.2.2.2.1 u hu)
            fun t ht => ref.2.2.2.2.2.2.1 t ht)
      · rw [h] at own
        exact BackgroundRoomFits.demands (S.fits A.inner x (single x h)).2.1 subset_rfl own.2.2.2.1 own.2.2.2.2.2.2.1
    · change RoomInRequirements ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at own
        have top : S.On A.inner {rule.member none rule.top} :=
          S.on_subset _ _ _ (singleton_subset_iff.mpr (mem_reads (rule := rule) (P := {e}) rfl h rule.top)) on.1
        have ref : (A.items e).Refines ((S.working A.inner).member (rule.operand rule.top)) :=
          (rule.need_pays _ _).refines.trans (own rule.top)
        exact fun U listed near => (S.fits A.inner _ top).2.2 U (ref.2.2.2.2.2.2.2.2.2.2.2.2.2 U listed) near
      · rw [h] at own
        exact fun U listed near => (S.fits A.inner x (single x h)).2.2 U (own.2.2.2.2.2.2.2.2.2.2.2.2.2 U listed) near
  good A := S.good A.inner
  reserve A := S.reserve A.inner
  reserve_nonnegative A := S.reserve_nonnegative A.inner
  reply A u index on ι reference angular carried seed lifts δ hδ := by
    have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
    have readRule (e : Fin (u + 1)) (_ : place (index e) = none) :
        (replyReferenceRequest (S.working A.inner).controls
          ((listRule_zero rule).reserve (A.items (index e)))
          ((listRule_zero rule).reserve_nonnegative (A.items (index e)))).Refines (S.admission A.inner) := by
      change (replyReferenceRequest (S.working A.inner).controls 0 le_rfl).Refines (S.admission A.inner)
      rw [replyReferenceRequest_zero]
      exact refines_replyReference _ (S.reserve_nonnegative A.inner)
    have sameMember (q : Option (Fin v)) (o : rule.Slot) :
        (listRule_zero rule).member q o = rule.member q o := by
      cases q <;> rfl
    have read : S.On A.inner {x | ∃ e o, (listRule_zero rule).member (place (index e)) o = x} := by
      refine S.on_subset _ _ _ ?_ on.1
      rintro x ⟨e, o, h⟩
      exact ⟨index e, mem_range_self e, o, (sameMember _ o).symm.trans h⟩
    exact (listRule_zero rule).scheduledReply_atReference S A.inner
      (fun e => place (index e)) (fun e => A.items (index e))
      (fun e => (single e).1) (fun e => (single e).2.2)
      read reference angular carried
      (PacketRequest.refines_refl _) rfl readRule seed lifts _
      (fun e => rule.scheduledCuts_chosen S A.inner (A.items (index e)) (place (index e)) _ _ _) δ hδ

#print axioms extendScheduledData

end Hilbert16.CleanRoom.JointGrowth.ListRule
