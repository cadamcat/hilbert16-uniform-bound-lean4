import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedList
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedRule
import Hilbert16.CleanRoom.Calculus.PreparedListExtension
import Hilbert16.CleanRoom.Calculus.PreparedListExtensionCuts
import Hilbert16.CleanRoom.Calculus.PreparedListExtensionSelections
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # A common numerical reply on the literal prepared extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

namespace PreparedListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : PreparedListRule V Y G Z g)
  (S : PreparedListAnswers V Y G)

set_option maxHeartbeats 1600000 in
/-- The reply of the longer list on a family with rate and gap comparisons.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,245–354,407–429`. -/
theorem extendedReply_of_rates_atCharges (a : S.Answer)
    {oldCharge : ∀ e, PacketAtom (Y e).core → ℝ} {oldJoin : Fin v → ℝ}
    {charge : PacketAtom Z.core → ℝ} {join : ℝ}
    (production : rule.ReplyAtCharges oldCharge oldJoin charge join) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    {W : PacketRequest m n k b} (B : ControlledPacketTests F b W ι)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B)
    (oldFit : (S.admission a).Refines W) (order : (S.working a).controls.taylorOrder = W.taylorOrder)
    {angles : Fin m → ℝ} (fixed : ∀ i, (B.test i).geometry.epsilon = angles)
    (precise : S.PreciseAtWithCharges a angles (fun _ => 0) oldJoin oldCharge)
    (ruleFit : ∀ e, pick e = none → (replyReferenceRequest (S.working a).controls (rule.reserve (items e))
      (rule.reserve_nonnegative (items e))).Refines W) :
    let A := B.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans oldFit) order
    ∀ (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ),
    ListReplyWithCharges (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) (fun _ => (S.good a).sets δ)
      (fun _ => 0) (fun e => occurrenceJoin oldJoin join (pick e))
      (fun e => occurrenceCharge oldCharge charge (pick e)) := by
  classical
  dsimp only
  intro rates seed lifts cuts chosen δ hδ
  let fit := (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans oldFit
  let A := B.weaken fit order
  letI := rule.slots
  letI : Nonempty rule.Slot := ⟨rule.top⟩
  obtain ⟨u, ⟨enc⟩⟩ : ∃ u, Nonempty (Fin (N + 1) × rule.Slot ≃ Fin (u + 1)) := by
    obtain ⟨u, card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Fin (N + 1) × rule.Slot))
    exact ⟨u, ⟨Fintype.equivFinOfCardEq card⟩⟩
  let member (c : Fin (N + 1) × rule.Slot) : Fin v := rule.member (pick c.1) c.2
  let index (x : Fin (u + 1)) : Fin v := member (enc.symm x)
  choose src srcLift answer using fun e =>
    rule.occurrence_atCharges production a (pick e) (items e) (paid e) (controlled e) index B angular carried fit order (ruleFit e) rates (seed e) (cuts e)
      (chosen e)
  let flags (x : Fin (u + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index x)).core ((A.withItems ((S.working a).items (index x))).test i) :=
    flagWithItems (S := items (enc.symm x).1) (src (enc.symm x).1 (enc.symm x).2 i)
  have place (c) : index (enc c) = member c := congrArg member (enc.symm_apply_apply c)
  have used : S.On a (range index) := S.on_subset a _ _
    (by rintro _ ⟨x, rfl⟩; exact ⟨(enc.symm x).1, (enc.symm x).2, rfl⟩) on
  have flagLift (e x i) : (flags x i).lift = (seed e i).lift := (srcLift _ _ i).trans (lifts _ e i)
  let reference := B.weaken oldFit order
  have read_eq : reference.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl = A :=
    family_weaken_trans B (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) oldFit rfl order
  have reply := precise index used ι reference
    (ControlledPacketTests.InAngularRooms.of_refines oldFit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried oldFit (fun _ => rfl)) fixed
  dsimp only at reply
  rw [read_eq] at reply
  obtain ⟨old, paidRates, charged, liftB, cutoffB, truncB, backB, growthB, far, farRates, farReady, columnsB⟩ :=
    reply flags (fun x y i => (flagLift 0 x i).trans (flagLift 0 y i).symm) δ hδ
  have agree (e o i) : CutoffSeedAgreement
      (evaluationCastCore (congrArg (fun x => (Y x).core) (place (e, o))) (old.evaluation (enc (e, o)) i)) (src e o i) := by
    have old := cutoffB (enc (e, o)) i
    have moved (d : Fin (N + 1) × rule.Slot) (at_d : d = (e, o)) (E : PacketEvaluation (Y (member d)).core
        ((A.withItems ((S.working a).items (member d))).test i)) (h : (Y (member d)).core = (Y (member (e, o))).core)
        (old : CutoffSeedAgreement E (flagWithItems (S' := (S.working a).items (member d)) (S := items d.1)
          (src d.1 d.2 i))) :
        CutoffSeedAgreement (evaluationCastCore h E) (src e o i) := by
      subst at_d
      exact old
    exact moved _ (enc.symm_apply_apply (e, o)) _ _ old
  choose cut M cutRates charges joins names memberLift memberCutoff memberCuts memberBackground using fun e =>
    answer e old (fun o => enc (e, o)) (fun o => place (e, o))
      (fun x => S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self x)) used)
      (fun x i => by rw [liftB]; exact flagLift e x i) growthB truncB backB (fun o i => agree e o i) charged (fun x => (paidRates x).2)
  let cuts' := (List.finRange (N + 1)).flatMap fun e => (cut e).comparisons
  let top : RateThreshold m := ⟨old.threshold.comparisons ++ cuts'⟩
  have topBase (i : ι) (w : ℝ) (h : top.Ready (A.test i).path w) : old.threshold.Ready (A.test i).path w :=
    fun d hd => h d (List.mem_append_left _ hd)
  have topCut (e : Fin (N + 1)) (i : ι) (w : ℝ) (h : top.Ready (A.test i).path w) : (cut e).Ready (A.test i).path w :=
    fun d hd => h d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hd⟩))
  have topNames : ∀ d ∈ top.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact old.threshold_expressions d hd
    · obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
      exact names e d hd
  have topRates : CommonFar A top := by
    intro d hd
    obtain ⟨t, ht, same⟩ := topNames d hd
    exact same ▸ rates t ht
  let raised (e : Fin (N + 1)) : ListMember old top (extendedList Y Z (pick e)) (items e) (extendedGrowth G g (pick e)) :=
    (M e).raise (topCut e)
  let J : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
      fun e => extendedList Y Z (pick e) := listEstimates (B := old) topRates topNames topBase raised rates
  refine ⟨J, fun e => ⟨(M e).bounds.sourcePrecision_positive.le, joins e⟩, charges, memberLift, memberCutoff, memberCuts, memberBackground, fun e => (M e).growth,
    ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  exact (raised e).column i u fun x => columnsB x i u after before good

private theorem ordinaryGrowth_on_weaker_request {ι : Type} {R W : PacketRequest m n k b}
    (B : ControlledPacketTests F b W ι) (fit : R.Refines W) (order : R.taylorOrder = W.taylorOrder)
    {H : RateThreshold m} (growth : OrdinaryRoomGrowth B.test H) :
    OrdinaryRoomGrowth (B.weaken fit order).test H := by
  obtain ⟨K, paid⟩ := growth
  refine ⟨K, fun i sign j z room past ready => ?_⟩
  exact paid i sign j z ((B.test i).weaken_domain_subset fit room)
    ((sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _).trans past) ready

/-- Read the extended list on the literal working family. The actual
reference supplies the earlier intervals of the old list and the new
rule. Source: `03-separation.tex:91–112,142–205`; `04-calculus.tex:42–77,95–158,223–241,245–354`. -/
theorem extendedReply_atReference_withCharges {ι : Type} (a : S.Answer)
    {oldCharge : ∀ e, PacketAtom (Y e).core → ℝ} {oldJoin : Fin v → ℝ}
    {charge : PacketAtom Z.core → ℝ} {join : ℝ}
    (production : rule.ReplyAtCharges oldCharge oldJoin charge join) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {W : PacketRequest m n k b}
    (B : ControlledPacketTests F b W ι) (angular : B.InAngularRooms) (carried : V.carrier.Carries B)
    (oldFit : (S.admission a).Refines W) (order : (S.working a).controls.taylorOrder = W.taylorOrder)
    {angles : Fin m → ℝ} (fixed : ∀ i, (B.test i).geometry.epsilon = angles)
    (precise : S.PreciseAtWithCharges a angles (fun _ => 0) oldJoin oldCharge)
    (ruleFit : ∀ e, pick e = none → (replyReferenceRequest (S.working a).controls (rule.reserve (items e))
      (rule.reserve_nonnegative (items e))).Refines W) :
    let A := B.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans oldFit) order
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ),
    ListReplyWithCharges (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
      (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => (S.good a).sets δ) (fun _ => 0) (fun e => occurrenceJoin oldJoin join (pick e))
      (fun e => occurrenceCharge oldCharge charge (pick e)) := by
  dsimp only
  let fit := (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans oldFit
  let A := B.weaken fit order
  intro seed lifts cuts chosen δ hδ
  obtain ⟨H, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical B (firstVerticalComparison_of_derivativeTaylor B)
  let earlier := rateGapInput B H rates regular
  have ready : CommonFar (earlier.weaken fit order) (earlier.weaken fit order).threshold :=
    rateGapInput_rates B rates regular
  have readRegular : OrdinaryRoomGrowth A.test H := ordinaryGrowth_on_weaker_request B fit order regular
  have readRates : CommonFar A H := rates
  have out := rule.extendedReply_of_rates_atCharges S a production pick items paid controlled on earlier angular
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ oldFit order fixed precise ruleFit ready
    seed lifts cuts chosen δ hδ
  exact ListReplyWithCharges.of_rates (W := ⟨(S.working a).controls, items⟩) (A := A)
    (rates := readRates) (growth := readRegular) out

#print axioms extendedReply_atReference_withCharges

end PreparedListRule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

variable {w : ℕ} {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ} {V : ServedChart C}

/-- The selected answer of the actual prepared extension pays the old
charges and the new rule's charge on the same admitted family. -/
theorem extendPrepared_preciseAtWithCharges (rule : ListRule V Y G Z g) (S : PreparedListAnswers V Y G)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (A : (rule.extendPrepared S place injective).Answer) {angles : Fin m → ℝ}
    {oldCharge : ∀ e, PacketAtom (Y e).core → ℝ} {oldJoin : Fin v → ℝ}
    {charge : PacketAtom Z.core → ℝ} {join : ℝ}
    (production : (listRule_zero rule).ReplyAtCharges oldCharge oldJoin charge join)
    (precise : S.PreciseAtWithCharges A.inner angles (fun _ => 0) oldJoin oldCharge) :
    (rule.extendPrepared S place injective).PreciseAtWithCharges A angles (fun _ => 0)
      (fun e => PreparedListRule.occurrenceJoin oldJoin join (place e))
      (fun e => PreparedListRule.occurrenceCharge oldCharge charge (place e)) := by
  intro u index on ι reference angular carried fixed
  dsimp only
  intro seed lifts δ hδ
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
  exact (listRule_zero rule).extendedReply_atReference_withCharges S A.inner production
    (fun e => place (index e)) (fun e => A.items (index e))
    (fun e => (single e).1) (fun e => (single e).2.2)
    read reference angular carried
    (PacketRequest.refines_refl _) rfl fixed precise readRule seed lifts _
    (fun e => rule.preparedCuts_chosen S A.inner (A.items (index e)) (place (index e)) _ _ _) δ hδ

#print axioms extendPrepared_preciseAtWithCharges

end Hilbert16.CleanRoom.JointGrowth.ListRule
