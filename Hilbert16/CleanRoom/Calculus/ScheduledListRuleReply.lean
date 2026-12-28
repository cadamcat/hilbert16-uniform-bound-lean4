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
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.SweptListRule
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawRateBounds
import Hilbert16.RequestRooms.AngularRooms
/-! # Source precision on the short columns of a list rule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

/-- The same joint estimates serve the short windows after adjoining
the comparisons used by the controlled family. -/
theorem ListReplyWithinAt.of_rates {W : ListRequest m n k v b} {ι : Type}
    {A : ControlledPacketTests F b W.controls ι} {cuts : ∀ e, WorkingCuts (Y e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (Y e).core ((A.withItems (W.items e)).test i)}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} {width : ℝ}
    {H : RateThreshold m} {rates : CommonFar A H} {growth : OrdinaryRoomGrowth A.test H}
    {J : OwnEstimates W (rateGapInput A H rates growth) Y}
    (reply : ListReplyWithinAt W (rateGapInput A H rates growth) Y cuts seed G Good width J) :
    ListReplyWithinAt W A Y cuts seed G Good width (namedEstimates J) := by
  obtain ⟨lift, cutoff, chosen, background, grows, far, numerical, ready, columns⟩ := reply
  have target {i : ι} {z : ℂ} (h : ForwardTarget A
      ⟨(rateGapInput A H rates growth).threshold.comparisons ++ far.comparisons⟩ i z) :
      ForwardTarget (rateGapInput A H rates growth) far i z := by
    obtain ⟨base, late⟩ := (RateThreshold.ready_append (rateGapInput A H rates growth).threshold far).mp h.2.2
    exact ⟨h.1, RateThreshold.Ready.rateReady base, late⟩
  exact ⟨lift, cutoff, chosen, background,
    fun e Q small => namedGrowth (A := A.withItems (W.items e)) (G := H) (rates := rates) (growth := growth)
      (grows e Q small), ⟨(rateGapInput A H rates growth).threshold.comparisons ++ far.comparisons⟩,
    rates_append numerical, fun i z h => ready i z (target h), fun e i u after h good => columns e i u after (target h) good⟩

/-- A lower bound on the sources of the literal short-window reply
at one answer. It is independent of the family and its angles.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,407–432`. -/
def ListAnswers.ShortSourceFloor (S : ListAnswers V Y G) (a : S.Answer) (floor : ℝ) : Prop :=
  ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (A : ControlledPacketTests F b (S.working a).controls ι), A.InAngularRooms → V.carrier.Carries A →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ∃ J : OwnEstimates ((S.working a).select index) A (fun e => Y (index e)),
        (∀ e, floor ≤ (J.bounds e).sourcePrecision) ∧
        ListReplyWithinAt ((S.working a).select index) A (fun e => Y (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) J

set_option maxHeartbeats 4500000 in
/-- Each output uses the working demands of its own operands. A uniform
source floor for the old occurrences and the new one therefore suffices,
without imposing any uniform lower bound on the join precision.
Source: `04-calculus.tex:223–241,245–354,407–432`. -/
theorem ListRule.shortSourceFloor_extend (rule : ListRule V Y G Z g) (S : ListAnswers V Y G)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    {precision : rule.ReplyPrecision} (reply : rule.ReplyWithPrecision precision)
    (a : LongAnswer S w) {floor next : ℝ} (old : S.ShortSourceFloor a.inner floor)
    (lower : ∀ e, next ≤ (rule.occurrencePrecision a.inner precision (place e) (a.items e)
      (fun _ => floor) (fun _ => 0)).1) :
    (rule.extend S place injective).ShortSourceFloor a next := by
  intro u index on ι T angular carried seed lifts δ hδ
  have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
  obtain ⟨threshold, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
  let A := rateGapInput T threshold rates regular
  have held : V.carrier.Carries A := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨J, paid, within⟩ :=
    rule.extendedReplyWithin_of_rates_with_precision S (precision := precision) (@reply)
      (fun _ => floor) (fun _ => 0) a.inner (fun e => place (index e)) (fun e => a.items (index e))
      (fun e => (single e).1) (fun e => (single e).2.2) (S.on_subset _ _ _ (ListRule.reads_index index) on.1)
      A angular held (rateGapInput_rates T rates regular)
      (width := (S.working a.inner).controls.safeIntervalLength / 3)
      (by
        intro t selected serves chosen align tolerance positive
        obtain ⟨B, source, short⟩ := old selected serves ι A angular held chosen align tolerance positive
        exact ⟨B, fun e => ⟨source e, (B.bounds e).joinPrecision_positive.le⟩, short⟩)
      seed lifts _ (fun e => rule.cuts_chosen S a.inner (a.items (index e)) (place (index e)) _ _ _) δ hδ
  exact ⟨namedEstimates J, fun e => (lower (index e)).trans (paid e).1, within.of_rates⟩

#print axioms ListReplyWithinAt.of_rates
#print axioms ListRule.shortSourceFloor_extend

end Hilbert16.CleanRoom.JointGrowth
