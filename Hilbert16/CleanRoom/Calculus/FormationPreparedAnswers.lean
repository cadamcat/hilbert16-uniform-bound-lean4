import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationInitialSelection
import Hilbert16.CleanRoom.Calculus.FormationLaterAsk
import Hilbert16.CleanRoom.Calculus.FormationLaterSelection
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.FormationPreparedSelection
import Hilbert16.CleanRoom.Calculus.FormationShortReply
import Hilbert16.CleanRoom.Calculus.FormationWorkingCuts
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared answers of a formed list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft (PreparedListAnswers)
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (refines_replyReference)

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {S : PreparedListAnswers V Y G LaterAsk}
  (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))

/-- The cuts chosen for one occurrence of the formed list. -/
def formationCuts (A : FormationAnswer S w) (e : Fin w) (on : rule.FormationOn place A {e}) :
    WorkingCuts (extendedList Y Z (place e)).core (A.working.member e) :=
  rule.cutsAt (S.working A.inner) (S.On A.inner) (S.cuts A.inner) (S.on_subset A.inner)
    (A.items e) (place e) (S.on_subset _ _ _ (reads_self e) on.1) (on.2 e rfl).1 (on.2 e rfl).2.1

/-- Restrict the served occurrences to the one at a selected position. -/
theorem formationOn_single {A : FormationAnswer S w} {P : Set (Fin w)}
    (on : rule.FormationOn place A P) {e : Fin w} (he : e ∈ P) : rule.FormationOn place A {e} := by
  have sub := singleton_subset_iff.mpr he
  exact ⟨S.on_subset _ _ _ (reads_mono sub) on.1, fun x hx => on.2 x (sub hx)⟩

/-- The occurrence reply reads the saved reserve on the same family and
with the same short safe-column width as the operand answer. -/
theorem formationReplyWithin (short : S.ShortWindows) (A : FormationAnswer S w) {u : ℕ}
    (index : Fin (u + 1) → Fin w) (on : rule.FormationOn place A (range index)) (ι : Type)
    (reference : ControlledPacketTests F b (S.admission A.inner) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let T := reference.weaken (refines_replyReference (S.working A.inner).controls (S.reserve_nonnegative A.inner)) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (place (index e))).core ((T.withItems (A.items (index e))).test i))
      (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (δ : ℝ), 0 < δ →
        ListReplyWithin (A.working.select index) T (fun e => extendedList Y Z (place (index e)))
          (fun e => rule.formationCuts place A (index e) (rule.formationOn_single place on (mem_range_self e)))
          seed (fun e => extendedGrowth G g (place (index e))) (fun _ => (S.good A.inner).sets δ)
          ((S.working A.inner).controls.safeIntervalLength / 3) := by
  dsimp only
  intro seed lifts δ positive
  let cut e := rule.formationCuts place A (index e) (rule.formationOn_single place on (mem_range_self e))
  have chosen e : rule.ChosenCutsAt (S.working A.inner) (S.On A.inner) (S.cuts A.inner)
      (A.items (index e)) (place (index e)) (cut e) :=
    rule.cutsAt_chosen (S.working A.inner) (S.On A.inner) (S.cuts A.inner) (S.on_subset A.inner) _ _ _ _ _
  exact rule.formationShortReply short A.inner (fun e => place (index e)) (fun e => A.items (index e))
    (fun e => (on.2 (index e) (mem_range_self e)).1) (fun e => (on.2 (index e) (mem_range_self e)).2.2)
    (S.on_subset _ _ _ (reads_index index) on.1) reference angular carried seed lifts cut chosen δ positive

/-- A rule extends the reserved answer of its operands. The later field
reads the authorization at the actual fitted pullback. The short and
full replies share the earlier admitted family.
Source: `04-calculus.tex:34–77,95–158,223–241,291–313,409–429`. -/
def formationAnswers (short : S.ShortWindows) (injective : Function.Injective place)
    (pulls : ∀ (A : FormationAnswer S w) (P : Set (Fin w)) (R : ListRequest m n k w b)
      (active : P.Nonempty) (on : rule.FormationOn place A P)
      (advance : ∀ e ∈ P, LaterRequestExtension (A.working.member e) (R.member e)),
        rule.PreservesLaterAsk LaterAsk place (S.working A.inner) A.items P R
          (rule.formationLaterRoom place injective active on advance).val) :
    PreparedListAnswers V (fun e => extendedList Y Z (place e)) (fun e => extendedGrowth G g (place e)) LaterAsk where
  Answer := FormationAnswer S w
  working := FormationAnswer.working
  On := rule.FormationOn place
  on_subset A P P' sub on := ⟨S.on_subset _ _ _ (reads_mono sub) on.1, fun e he => on.2 e (sub he)⟩
  cuts := rule.formationCuts place
  cuts_canonical A e on := rule.cutsAt_canonical (S.working A.inner) (S.On A.inner) (S.cuts A.inner)
    (S.on_subset A.inner) (S.cuts_canonical A.inner) _ _ _ _ _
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
  initial := rule.formationInitial place
  later A P R active on advance allowed :=
    rule.formationLater place injective active on advance (pulls A P R active on advance) allowed
  later_bounded A P active on joinless R₀ T :=
    rule.formationLaterBounded place injective active on joinless R₀ T
  good A := S.good A.inner
  reserve A := S.reserve A.inner
  reserve_nonnegative A := S.reserve_nonnegative A.inner
  reply A _ index on ι reference angular carried seed lift δ positive :=
    (rule.formationReplyWithin place short A index on ι reference angular carried seed lift δ positive).full
      (by
        change (S.working A.inner).controls.safeIntervalLength / 3 ≤
          (S.working A.inner).controls.safeIntervalLength
        exact div_le_self (S.working A.inner).controls.safeIntervalLength_positive.le (by norm_num))

/-- The output retains the selected answer's short windows. -/
theorem formationAnswers_shortWindows (short : S.ShortWindows) (injective : Function.Injective place)
    (pulls : ∀ (A : FormationAnswer S w) (P : Set (Fin w)) (R : ListRequest m n k w b)
      (active : P.Nonempty) (on : rule.FormationOn place A P)
      (advance : ∀ e ∈ P, LaterRequestExtension (A.working.member e) (R.member e)),
        rule.PreservesLaterAsk LaterAsk place (S.working A.inner) A.items P R
          (rule.formationLaterRoom place injective active on advance).val) :
    (rule.formationAnswers place short injective pulls).ShortWindows where
  fits A := short.fits A.inner
  orders A := short.orders A.inner
  reply A _ index on ι reference angular carried seed lift δ positive :=
    rule.formationReplyWithin place short A index on ι reference angular carried seed lift δ positive

#print axioms formationAnswers
#print axioms formationAnswers_shortWindows

end Hilbert16.CleanRoom.JointGrowth.ListRule
