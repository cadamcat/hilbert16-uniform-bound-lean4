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
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RequestRooms.AngularRooms
/-! # The short sweep windows of a list rule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : ListAnswers V Y G)

set_option maxHeartbeats 1600000 in
/-- If the operands certify safe columns on good windows of a given
width, the extended list certifies columns on those same windows.
Source: `03-separation.tex:91–112,149–205` and
`04-calculus.tex:46–77,95–127,223–241,245–354`. -/
theorem extendedReplyWithin_of_rates (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (rates : CommonFar A A.threshold) {width δ : ℝ}
    (read : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
      (flags : ∀ e i, PacketFlagEvaluation (Y (index e)).core
        ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (flags e i).lift = (flags e' i).lift) →
        ListReplyWithin ((S.working a).select index) A (fun e => Y (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _
            (singleton_subset_iff.mpr (mem_range_self e)) on)) flags
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) width)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) :
    ListReplyWithin (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) (fun _ => (S.good a).sets δ) width := by
  classical
  let := rule.slots
  let : Nonempty rule.Slot := ⟨rule.top⟩
  obtain ⟨u, ⟨enc⟩⟩ : ∃ u, Nonempty (Fin (N + 1) × rule.Slot ≃ Fin (u + 1)) := by
    obtain ⟨u, card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Fin (N + 1) × rule.Slot))
    exact ⟨u, ⟨Fintype.equivFinOfCardEq card⟩⟩
  let member (c : Fin (N + 1) × rule.Slot) : Fin v := rule.member (pick c.1) c.2
  let index (x : Fin (u + 1)) : Fin v := member (enc.symm x)
  choose src srcLift answer using fun e =>
    rule.occurrence a (pick e) (items e) (paid e) (controlled e) index A angular carried rates (seed e) (cuts e)
      (chosen e)
  let flags (x : Fin (u + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index x)).core ((A.withItems ((S.working a).items (index x))).test i) :=
    flagWithItems (S := items (enc.symm x).1) (src (enc.symm x).1 (enc.symm x).2 i)
  have place (c) : index (enc c) = member c := congrArg member (enc.symm_apply_apply c)
  have used : S.On a (range index) := S.on_subset a _ _
    (by rintro _ ⟨x, rfl⟩; exact ⟨(enc.symm x).1, (enc.symm x).2, rfl⟩) on
  have flagLift (e x i) : (flags x i).lift = (seed e i).lift := (srcLift _ _ i).trans (lifts _ e i)
  obtain ⟨B, liftB, cutoffB, truncB, backB, growthB, far, farRates, farReady, columnsB⟩ :=
    read index used flags (fun x y i => (flagLift 0 x i).trans (flagLift 0 y i).symm)
  have agree (e o i) : CutoffSeedAgreement
      (evaluationCastCore (congrArg (fun x => (Y x).core) (place (e, o))) (B.evaluation (enc (e, o)) i)) (src e o i) := by
    have old := cutoffB (enc (e, o)) i
    have moved (d : Fin (N + 1) × rule.Slot) (at_d : d = (e, o)) (E : PacketEvaluation (Y (member d)).core
        ((A.withItems ((S.working a).items (member d))).test i)) (h : (Y (member d)).core = (Y (member (e, o))).core)
        (old : CutoffSeedAgreement E (flagWithItems (S' := (S.working a).items (member d)) (S := items d.1)
          (src d.1 d.2 i))) :
        CutoffSeedAgreement (evaluationCastCore h E) (src e o i) := by
      subst at_d
      exact old
    exact moved _ (enc.symm_apply_apply (e, o)) _ _ old
  choose cut M cutRates names memberLift memberCutoff memberCuts memberBackground using fun e =>
    answer e B (fun o => enc (e, o)) (fun o => place (e, o))
      (fun x => S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self x)) used)
      (fun x i => by rw [liftB]; exact flagLift e x i) growthB truncB backB fun o i => agree e o i
  let cuts' := (List.finRange (N + 1)).flatMap fun e => (cut e).comparisons
  let top : RateThreshold m := ⟨B.threshold.comparisons ++ cuts'⟩
  have topBase (i : ι) (w : ℝ) (h : top.Ready (A.test i).path w) : B.threshold.Ready (A.test i).path w :=
    fun d hd => h d (List.mem_append_left _ hd)
  have topCut (e : Fin (N + 1)) (i : ι) (w : ℝ) (h : top.Ready (A.test i).path w) : (cut e).Ready (A.test i).path w :=
    fun d hd => h d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hd⟩))
  have topNames : ∀ d ∈ top.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact B.threshold_expressions d hd
    · obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
      exact names e d hd
  have topRates : CommonFar A top := by
    intro d hd
    obtain ⟨t, ht, same⟩ := topNames d hd
    exact same ▸ rates t ht
  let raised (e : Fin (N + 1)) : ListMember B top (extendedList Y Z (pick e)) (items e) (extendedGrowth G g (pick e)) :=
    (M e).raise (topCut e)
  let J : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
      fun e => extendedList Y Z (pick e) := listEstimates (B := B) topRates topNames topBase raised rates
  refine ⟨J, memberLift, memberCutoff, memberCuts, memberBackground, fun e => (M e).growth,
    ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  exact (raised e).column i u fun x => columnsB x i u after before good

/-- The ordinary extension of the selected list answers retains their
short sweep windows. The width is the one of the actual old answer.
Source: `03-separation.tex:149–172` and
`04-calculus.tex:59–77,95–127,223–241`. -/
theorem extend_shortWindows {w : ℕ} (short : S.ShortWindows) (place : Fin w → Option (Fin v))
    (injective : Function.Injective place) :
    (rule.extend S place injective).ShortWindows where
  fits a := short.fits a.inner
  orders a := short.orders a.inner
  reply a u index on ι A angular carried seed lifts δ positive := by
    obtain ⟨K, rates, regular⟩ :=
      rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
    let input := rateGapInput A K rates regular
    have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
    let cuts (e : Fin (u + 1)) :=
      (rule.extend S place injective).cuts a (index e)
        ((rule.extend S place injective).on_subset a _ _
          (singleton_subset_iff.mpr (mem_range_self e)) on)
    have chosen (e : Fin (u + 1)) :
        rule.Cuts S a.inner (a.items (index e)) (place (index e)) (cuts e) :=
      rule.cuts_chosen S a.inner (a.items (index e)) (place (index e))
        (S.on_subset _ _ _ (reads_self (rule := rule) (index e))
          (S.on_subset _ _ _ (reads_mono (singleton_subset_iff.mpr (mem_range_self e))) on.1))
        (single e).1 (single e).2.1
    have earlier := rule.extendedReplyWithin_of_rates S a.inner (fun e => place (index e))
      (fun e => a.items (index e)) (fun e => (single e).1) (fun e => (single e).2.2)
      (S.on_subset _ _ _ (reads_index index) on.1) input angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (rateGapInput_rates A rates regular)
      (fun index on flags lifts => short.reply a.inner index on ι input angular
        ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ flags lifts δ positive)
      seed lifts cuts chosen
    exact earlier.of_rates

#print axioms extendedReplyWithin_of_rates
#print axioms extend_shortWindows

end Hilbert16.CleanRoom.JointGrowth.ListRule
