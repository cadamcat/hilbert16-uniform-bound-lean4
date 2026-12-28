import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # A prepared list reply on its earlier reference -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListRule

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {ι : Type}

private theorem ordinaryGrowth_on_weaker_request {R W : PacketRequest m n k b}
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
theorem extendedReply_atReference (rule : PreparedListRule V Y G Z g)
    (S : PreparedListAnswers V Y G) (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {W : PacketRequest m n k b}
    (B : ControlledPacketTests F b W ι) (angular : B.InAngularRooms) (carried : V.carrier.Carries B)
    (oldFit : (S.admission a).Refines W) (order : (S.working a).controls.taylorOrder = W.taylorOrder)
    (ruleFit : ∀ e, pick e = none → (replyReferenceRequest (S.working a).controls (rule.reserve (items e))
      (rule.reserve_nonnegative (items e))).Refines W) :
    let A := B.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans oldFit) order
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ),
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
      (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => (S.good a).sets δ) := by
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
  have out := rule.extendedReply_of_rates S a pick items paid controlled on earlier angular
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ oldFit order ruleFit ready
    seed lifts cuts chosen δ hδ
  exact ListReply.of_rates (W := ⟨(S.working a).controls, items⟩) (A := A)
    (rates := readRates) (growth := readRegular) out

#print axioms extendedReply_atReference

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListRule
