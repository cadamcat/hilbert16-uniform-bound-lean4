import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptLongReply
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.RequestRooms.AngularRooms
/-! # Append a member with native sweeps to the finite answers

The extended answer remembers the actual plan of its swept member
when that member is served. Both the preserved and the new members
read the same working family on the union of their good windows.
Source: `03-separation.tex:91–112,149–205,1211–1254`;
`04-calculus.tex:95–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation OwnPlanRequests

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
  {V : ServedChart C} (own : SweptOwnPlans V Z g) (S : ListAnswers V Y G)

namespace SweptOwnPlans

/-- The extra slot's native plan at the controls of the saved old answer. -/
private def FitsKey (place : Fin w → Option (Fin v)) (a : LongAnswer S w) (R : PacketRequest m n k b) : Prop :=
  ∃ e, place e = none ∧
    a.items e = (own.plan R).lowerAngles (S.working a.inner).controls.maximumJoinEpsilon
      (S.working a.inner).controls.maximumJoinEpsilon_positive ∧
    LaterRequestExtension (a.items e) ((S.working a.inner).controls.withItems (a.items e)) ∧
    closure (S.working a.inner).controls.ordinary.larger ⊆ own.box

/-- Select the native swept request only from the actual fitted slot. -/
private def requestKey (place : Fin w → Option (Fin v)) (a : LongAnswer S w) :
    Option (PacketRequest m n k b) := by
  classical
  exact if h : ∃ R, own.FitsKey S place a R then some h.choose else none

private theorem requestKey_fit {place : Fin w → Option (Fin v)} {a : LongAnswer S w}
    {R : PacketRequest m n k b} (selected : own.requestKey S place a = some R) : own.FitsKey S place a R := by
  classical
  unfold requestKey at selected
  split_ifs at selected with h
  obtain rfl := Option.some.inj selected
  exact h.choose_spec

private theorem requestKey_exists {place : Fin w → Option (Fin v)} {a : LongAnswer S w}
    (fit : ∃ R, own.FitsKey S place a R) : ∃ R, own.requestKey S place a = some R :=
  ⟨fit.choose, by simp only [requestKey, dite_eq_left fit]⟩

private def extensionSweeps (place : Fin w → Option (Fin v)) (a : LongAnswer S w) : GoodSweeps V.chart :=
  match own.requestKey S place a with
  | none => S.good a.inner
  | some R => (S.good a.inner).append (own.good R)

private theorem extensionSweeps_fits (short : S.ShortWindows) (place : Fin w → Option (Fin v)) (a : LongAnswer S w) :
    closure (S.working a.inner).controls.ordinary.larger ⊆ (own.extensionSweeps S place a).sweeps.near := by
  cases h : own.requestKey S place a with
  | none =>
    rw [extensionSweeps, h]
    exact short.fits a.inner
  | some R =>
    obtain ⟨_, _, _, _, room⟩ := own.requestKey_fit S h
    rw [extensionSweeps, h]
    exact subset_inter (short.fits a.inner) (room.trans (own.good_fits R))

private theorem extensionSweeps_orders (short : S.ShortWindows) (place : Fin w → Option (Fin v))
    (a : LongAnswer S w) :
    (own.extensionSweeps S place a).sweeps.order ≤ (S.working a.inner).controls.jetOrder ∧
    (own.extensionSweeps S place a).sweeps.order ≤ (S.working a.inner).controls.taylorOrder := by
  cases h : own.requestKey S place a with
  | none =>
    rw [extensionSweeps, h]
    exact short.orders a.inner
  | some R =>
    obtain ⟨e, _, planned, later, _⟩ := own.requestKey_fit S h
    have jet : (own.plan R).jetOrder = (a.items e).jetOrder := (congrArg PacketRequest.jetOrder planned).symm
    have taylor : (own.plan R).taylorOrder = (a.items e).taylorOrder :=
      (congrArg PacketRequest.taylorOrder planned).symm
    have controls := (refines_iff.mp later.1).1
    rw [extensionSweeps, h]
    exact ⟨max_le (short.orders a.inner).1 (((own.good_orders R).1.trans_eq jet).trans controls.jet),
      max_le (short.orders a.inner).2 (((own.good_orders R).2.trans_eq taylor).trans controls.taylor)⟩

set_option maxHeartbeats 3200000 in
/-- The extended answer has its own reply on the short native windows of
the preserved and the added sweeps. -/
private theorem extensionReply (short : S.ShortWindows) (c₀ : Fin v) (place : Fin w → Option (Fin v))
    (injective : Function.Injective place) (a : LongAnswer S w) {u : ℕ} (index : Fin (u + 1) → Fin w)
    (on : own.toOwnPlanRequests.extensionOn S c₀ place a (range index)) {ι : Type}
    (T : ControlledPacketTests F b (extensionWorking S a).controls ι) (angular : T.InAngularRooms)
    (carried : V.carrier.Carries T)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (place (index e))).core
      ((T.withItems (a.items (index e))).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (δ : ℝ) (positive : 0 < δ) :
    ListReplyWithin ((extensionWorking S a).select index) T (fun e => extendedList Y Z (place (index e)))
      (fun e => own.toOwnPlanRequests.extensionCuts S c₀ place a (index e)
        ⟨S.on_subset _ _ _ (reads_mono (singleton_subset_iff.mpr (mem_range_self e))) on.1,
          fun x hx => on.2 x ((singleton_subset_iff.mpr (mem_range_self e)) hx)⟩)
      seed (fun e => extendedGrowth G g (place (index e))) (fun _ => (own.extensionSweeps S place a).sets δ)
      ((S.working a.inner).controls.safeIntervalLength / 3) := by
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
  by_cases new : ∃ e, pick e = none
  · have existsKey : ∃ R, own.FitsKey S place a R := by
      obtain ⟨e, he⟩ := new
      have fitted : own.toOwnPlanRequests.Fitted S a.inner none (items e) := he ▸ fit e
      obtain ⟨R, eq⟩ := fitted.2.1
      exact ⟨R, index e, he, eq, fitted.2.2.1, fitted.2.2.2.2.1⟩
    obtain ⟨R, key⟩ := own.requestKey_exists S existsKey
    obtain ⟨e₀, at₀, plan, _, _⟩ := own.requestKey_fit S key
    have equal : ∀ e, pick e = none → items e =
        (own.plan R).lowerAngles (S.working a.inner).controls.maximumJoinEpsilon
          (S.working a.inner).controls.maximumJoinEpsilon_positive := by
      intro e he
      exact (congrArg a.items (injective (he.trans at₀.symm))).trans plan
    rw [extensionSweeps, key]
    change ListReplyWithin (⟨(S.working a.inner).controls, items⟩ : ListRequest m n k (u + 1) b) T
      (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => ((S.good a.inner).append (own.good R)).sets δ) ((S.working a.inner).controls.safeIntervalLength / 3)
    exact own.longReply S short a.inner R c₀ pick items pay fit new equal onInner T angular carried seed lifts cuts chosen δ positive
  · have old (e) : (pick e).isSome = true := by
      cases h : pick e with
      | none => exact (new ⟨e, h⟩).elim
      | some x => rfl
    obtain ⟨K, rates, regular⟩ :=
      rateGapOrdinaryGrowth_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
    let numerical := rateGapInput T K rates regular
    have carried' : V.carrier.Carries numerical := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
    have reply := own.toOwnPlanRequests.longReplyWithoutNew_of_rates (g := g) S a.inner pick items pay fit old onInner
      numerical (rateGapInput_rates T rates regular) seed lifts cuts chosen δ
      (fun index on flags lifts => short.reply a.inner index on ι numerical angular carried' flags lifts δ positive)
    obtain ⟨J, read, cutoff, chosen, back, grows, far, farRates, ready, columns⟩ :=
      ListReplyWithin.of_rates (W := (extensionWorking S a).select index) (rates := rates) (growth := regular) reply
    refine ⟨J, read, cutoff, chosen, back, grows, far, farRates, ready, fun e i u after target windows => ?_⟩
    exact columns e i u after target (windows.mono fun j => by
      cases h : own.requestKey S place a with
      | none => rw [extensionSweeps, h]
      | some R =>
        rw [extensionSweeps, h]
        change ((S.good a.inner).append (own.good R)).sets δ j ⊆ (S.good a.inner).sets δ j
        rw [GoodSweeps.sets_append]
        exact inter_subset_left)

/-- Extend the finite answers by a scalar with native sweeps on the
same served chart, preserving its actual new request key. -/
def extendSwept (short : S.ShortWindows) (c₀ : Fin v) (place : Fin w → Option (Fin v))
    (injective : Function.Injective place) :
    ListAnswers V (fun e => extendedList Y Z (place e)) (fun e => extendedGrowth G g (place e)) :=
  own.toOwnPlanRequests.extendWith S c₀ place injective (own.extensionSweeps S place)
    (fun a {_} index on ι T angular carried seed lifts δ positive =>
      (own.extensionReply S short c₀ place injective a index on T angular carried seed lifts δ positive).full
        (by
          change (S.working a.inner).controls.safeIntervalLength / 3 ≤ (S.working a.inner).controls.safeIntervalLength
          linarith [(S.working a.inner).controls.safeIntervalLength_positive]))

/-- An extended list can be used again with the same short-window
condition, so several swept members may be appended. -/
theorem extendSwept_shortWindows (short : S.ShortWindows) (c₀ : Fin v) (place : Fin w → Option (Fin v))
    (injective : Function.Injective place) :
    (own.extendSwept S short c₀ place injective).ShortWindows where
  fits := own.extensionSweeps_fits S short place
  orders := own.extensionSweeps_orders S short place
  reply a u index on ι T angular carried seed lifts δ positive :=
    own.extensionReply S short c₀ place injective a index on T angular carried seed lifts δ positive

#print axioms SweptOwnPlans.extendSwept
#print axioms SweptOwnPlans.extendSwept_shortWindows

end SweptOwnPlans
end Hilbert16.CleanRoom.JointGrowth
