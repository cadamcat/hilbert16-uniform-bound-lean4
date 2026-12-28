import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnReply
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListExtension
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed floor at the actual key of a swept member -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.OneRateLayers (requestedMainLabels)
open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation OwnPlanRequests

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
  {V : ServedChart C} (own : SweptOwnPlans V Z g) (S : ListAnswers V Y G)

namespace SweptOwnPlans

open private FitsKey requestKey requestKey_fit requestKey_exists extensionSweeps from
  Hilbert16.CleanRoom.WeightedCurves.SweptListExtension

/-- The rates use the labels named by the request and all its
owned main occurrences. Changing the controls preserves this set. -/
theorem requested_eq {R Q : PacketRequest m n k b}
    (labels : R.labels = Q.labels) (uses : R.domainUses = Q.domainUses) :
    requestedMainLabels R = requestedMainLabels Q := by
  simp only [requestedMainLabels, labels, uses]

set_option maxHeartbeats 5500000 in
/-- Each selected occurrence of the primitive has the labels of its
own planned answer. The floor is shared by the old reply and that
answer. A sublist of old occurrences needs only the old sweeps.
Source: `03-separation.tex:91–112,149–205`;
`04-calculus.tex:34–77,95–127,223–241,407–432`. -/
theorem shortSourceFloor_extendSwept (short : S.ShortWindows) (c₀ : Fin v)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (a : LongAnswer S w) {floor : ℝ} (source : S.ShortSourceFloor a.inner floor)
    (paid : ∀ R e, place e = none → requestedMainLabels (own.plan R) = requestedMainLabels (a.items e) →
      (own.plan R).derivatives = (a.items e).derivatives → own.ReplyAtFloor R floor) :
    (own.extendSwept S short c₀ place injective).ShortSourceFloor a floor := by
  intro u index on ι T angular carried seed lifts δ positive
  classical
  let pick (e : Fin (u + 1)) := place (index e)
  let items (e : Fin (u + 1)) := a.items (index e)
  have pay e := (on.2 (index e) (mem_range_self e)).1
  have fit e := (on.2 (index e) (mem_range_self e)).2
  have onInner : S.On a.inner {x | ∃ e, pick e = some x} :=
    S.on_subset _ _ _ (fun x ⟨e, h⟩ => Or.inr ⟨index e, mem_range_self e, h⟩) on.1
  let cuts e := own.toOwnPlanRequests.extensionCuts S c₀ place a (index e)
    ⟨S.on_subset _ _ _ (reads_mono (singleton_subset_iff.mpr (mem_range_self e))) on.1,
      fun x hx => on.2 x ((singleton_subset_iff.mpr (mem_range_self e)) hx)⟩
  have chosen e : Cuts (Z := Z) S a.inner (items e) (pick e) (cuts e) :=
    own.toOwnPlanRequests.memberCuts_chosen S a.inner (items e) (pick e) _ _ _
  obtain ⟨K, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
  let numerical := rateGapInput T K rates regular
  have carried' : V.carrier.Carries numerical := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  by_cases new : ∃ e, pick e = none
  · have existsKey : ∃ R, FitsKey own S place a R := by
      obtain ⟨e, he⟩ := new
      have fitted : own.toOwnPlanRequests.Fitted S a.inner none (items e) := he ▸ fit e
      obtain ⟨R, eq⟩ := fitted.2.1
      exact ⟨R, index e, he, eq, fitted.2.2.1, fitted.2.2.2.2.1⟩
    obtain ⟨R, key⟩ := requestKey_exists own S existsKey
    obtain ⟨e₀, at₀, plan, _, _⟩ := requestKey_fit own S key
    have equal : ∀ e, pick e = none → items e =
        (own.plan R).lowerAngles (S.working a.inner).controls.maximumJoinEpsilon
          (S.working a.inner).controls.maximumJoinEpsilon_positive := by
      intro e he
      exact (congrArg a.items (injective (he.trans at₀.symm))).trans plan
    have independent := paid R e₀ at₀ (congrArg requestedMainLabels plan).symm
      (congrArg PacketRequest.derivatives plan).symm
    obtain ⟨J, rate, bounds⟩ := own.measuredLongReply S short a.inner R source independent c₀ pick items pay fit
      new equal onInner numerical angular carried' (rateGapInput_rates T rates regular) seed lifts cuts chosen δ positive
    refine ⟨namedEstimates J, rate, ?_⟩
    change ListReplyWithinAt (⟨(S.working a.inner).controls, items⟩ : ListRequest m n k (u + 1) b) T
      (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => (extensionSweeps own S place a).sets δ) ((S.working a.inner).controls.safeIntervalLength / 3)
      (namedEstimates J)
    rw [extensionSweeps, key]
    exact bounds.of_rates
  · have old (e) : (pick e).isSome = true := by
      cases h : pick e with
      | none => exact (new ⟨e, h⟩).elim
      | some x => rfl
    obtain ⟨J, rate, bounds⟩ := own.toOwnPlanRequests.measuredWithoutNew (g := g) S a.inner pick items pay fit
      old onInner numerical (rateGapInput_rates T rates regular) seed lifts cuts chosen δ positive source angular carried'
    obtain ⟨read, cutoff, chosen, back, grows, far, farRates, ready, columns⟩ := bounds.of_rates
    refine ⟨namedEstimates J, rate, read, cutoff, chosen, back, grows, far, farRates, ready,
      fun e i u after target windows => ?_⟩
    apply columns e i u after target
    refine windows.mono fun j => ?_
    change (extensionSweeps own S place a).sets δ j ⊆ (S.good a.inner).sets δ j
    cases h : requestKey own S place a with
    | none => rw [extensionSweeps, h]
    | some R =>
      rw [extensionSweeps, h, GoodSweeps.sets_append]
      exact inter_subset_left

/-- Precision at a prescribed finite set of main occurrences and word lengths, before
the controls of the planned family are chosen.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:34–77,95–127`. -/
def MeasuredItems : Prop :=
  (∀ R, (own.plan R).derivatives = R.derivatives) ∧
  ∀ (labels : Finset (Bool × PacketLabel m)) (N : ℕ), ∃ floor : ℝ, 0 < floor ∧
    ∀ R, requestedMainLabels (own.plan R) ⊆ labels → (own.plan R).derivatives.sup List.length ≤ N →
      own.ReplyAtFloor R floor

theorem ReplyAtFloor.mono {own : SweptOwnPlans V Z g} {R : PacketRequest m n k b} {x y : ℝ}
    (h : own.ReplyAtFloor R x) (le : y ≤ x) : own.ReplyAtFloor R y := by
  intro O J closed planned later fits box u ι A angular carried rates seed lifts δ positive
  obtain ⟨E, D, paid, bounds⟩ := h O J closed planned later fits box A angular carried rates seed lifts δ positive
  exact ⟨E, D, le.trans paid, bounds⟩

theorem _root_.Hilbert16.CleanRoom.JointGrowth.ListAnswers.ShortSourceFloor.mono
    {S : ListAnswers V Y G} {a : S.Answer} {x y : ℝ}
    (h : S.ShortSourceFloor a x) (le : y ≤ x) : S.ShortSourceFloor a y := by
  intro u index on ι A angular carried seed lifts δ positive
  obtain ⟨B, paid, bounds⟩ := h index on ι A angular carried seed lifts δ positive
  exact ⟨B, fun e => le.trans (paid e), bounds⟩

#print axioms shortSourceFloor_extendSwept

end SweptOwnPlans
end Hilbert16.CleanRoom.JointGrowth
