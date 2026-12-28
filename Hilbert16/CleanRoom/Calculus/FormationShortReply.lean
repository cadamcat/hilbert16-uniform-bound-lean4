import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationInitialSelection
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.FormationWorkingCuts
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # Reserved replies of a formed list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft (PreparedListAnswers)
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (refines_replyReference)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {Z : FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}

section Occurrence

variable (rule : ListRule V Y G Z g) (working : ListRequest m n k v b)
  (on : Set (Fin v) → Prop) (oldCuts : ∀ x, on {x} → WorkingCuts (Y x).core (working.member x))
/-- The background truncation of one member of the answer, read in the atlas of the new scalar. -/
private theorem movedCutAt_congr {x y : Fin v} (h : x = y) (hx : on {x}) (hy : on {y}) (l : Fin m)
    (sign : Bool) (j : Fin m) (t : TransitionRequest m) (tx : t ∈ (working.member x).transitions)
    (ty : t ∈ (working.member y).transitions) (matchAt : t.Matches sign j 0) :
    moveCut (sameAtlas (Y x) Z) ((oldCuts x hx).backgroundTruncation l sign j t tx matchAt) =
      moveCut (sameAtlas (Y y) Z) ((oldCuts y hy).backgroundTruncation l sign j t ty matchAt) := by
  subst h
  rfl


set_option maxHeartbeats 1600000 in
/-- One occurrence of a member of the longer list: its determinations supply those of the members which it reads, and
estimates of these members give its own estimates with the chosen truncations.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–354,407–429`. -/
theorem occurrenceAt
    (canonical : ∀ x (h : on {x}) t ht, ((oldCuts x h).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fitsOld : ∀ x, on {x} → FitsAll (Y x).core working.controls.ordinary (working.member x))
    (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : rule.PaidAt working R q)
    (controlled : rule.ControlledAt working q R) {u : ℕ}
    (index : Fin (u + 1) → Fin v) {ι : Type} (A : ControlledPacketTests F b working.controls ι)
    (angular : A.InAngularRooms) (carried : V.carrier.Carries A) (rates : CommonFar A A.threshold)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y Z q).core ((A.withItems R).test i))
    (w : WorkingCuts (extendedList Y Z q).core (working.controls.withItems R)) (chosen : rule.ChosenCutsAt working on oldCuts R q w) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (rule.member q o)).core ((A.withItems R).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (B : OwnEstimates (working.select index) A fun x => Y (index x)) (place : rule.Slot → Fin (u + 1))
        (at_o : ∀ o, index (place o) = rule.member q o) (single : ∀ x, on {index x}),
        (∀ x i, (B.evaluation x i).lift = (E i).lift) →
        (∀ x Q, Q.Refines (working.member (index x)) →
          PacketLabelGrowth (A.withItems (working.items (index x))) (B.evaluation x) Q (G (index x) Q)) →
        (∀ x t ht, ((B.bounds x).transition t ht).truncation = (oldCuts (index x) (single x)).truncation t ht) →
        (∀ x l sign j t ht matchAt, ((B.bounds x).background_transition l sign j t ht matchAt).truncation =
          (oldCuts (index x) (single x)).backgroundTruncation l sign j t ht matchAt) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg (fun x => (Y x).core) (at_o o)) (B.evaluation (place o) i))
          (src o i)) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut (extendedList Y Z q) R (extendedGrowth G g q)),
          CommonFar A cut ∧ (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
          ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
            w.backgroundTruncation l sign j t ht matchAt := by
  classical
  rcases q with _ | x
  · obtain ⟨src, lifts, answer⟩ :=
      rule.reply (W := working.select index) A angular carried R controlled.1 controlled.2 E
    refine ⟨src, lifts, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    obtain ⟨cut, M, cutRates, names, liftM, cutoffM, main, back⟩ := answer (fun x => Y (index x)) B place
      (fun o => congrArg Y (at_o o)) rates (fun x y i => (liftB x i).trans (liftB y i).symm) (liftB (place rule.top))
      (fun x => G (index x)) growthB (fun o => congrArg G (at_o o))
      (fun o => by
        have h := paid o
        change (rule.need (rule.operand o) R).Refines (working.member (index (place o)))
        rw [show index (place o) = rule.operand o from at_o o]
        exact h)
      (fun o i => agree o i) (fun o t ht => by rw [truncB]; exact canonical _ (single (place o)) t _)
      (fun x => And.left (fitsOld (index x) (single x)))
    refine ⟨cut, M, cutRates, names, liftM, cutoffM, fun t ht => (main t ht).trans (chosen.1 t ht).symm,
      fun l sign j t ht matchAt => ?_⟩
    have second := chosen.2
    rcases h : rule.backgrounds with _ | o
    · simp only [h] at back second
      exact (back l sign j t ht matchAt).trans (second l sign j t ht matchAt).symm
    · simp only [h] at back second
      have operandOn : on {rule.operand o} := by
        have h' := single (place o)
        rwa [show index (place o) = rule.operand o from at_o o] at h'
      have inOperand : t ∈ (working.member (rule.operand o)).transitions := paid.transition o ht
      have inPlace : t ∈ (working.member (index (place o))).transitions := by
        rw [show index (place o) = rule.operand o from at_o o]
        exact inOperand
      rw [back l sign j t ht inPlace matchAt, backB (place o) l sign j t inPlace matchAt,
        second operandOn l sign j t ht inOperand matchAt]
      exact movedCutAt_congr working on oldCuts (at_o o) (single (place o)) operandOn l sign j t inPlace inOperand matchAt
  · refine ⟨fun _ => E, fun _ _ => rfl, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    have at_x : index (place rule.top) = x := at_o rule.top
    subst x
    let own := ListMember.own B (cut := B.threshold) (fun _ _ h => h) (place rule.top) (growthB (place rule.top))
    obtain ⟨M, read⟩ := own.restrict (S' := R) paid
    have keep : ∀ t ∈ R.transitions, t ∈ (working.items (index (place rule.top))).transitions :=
      paid.2.2.2.2.2.2.1
    have trunc := chosen (single (place rule.top))
    refine ⟨B.threshold, M, fun d hd => ?_, B.threshold_expressions, fun i => (read.lift i).trans (liftB _ i), fun i => ?_,
      fun t ht => (read.transition t (keep t ht) ht).trans ((truncB _ t (keep t ht)).trans (trunc.1 t ht (keep t ht)).symm),
      fun l sign j t ht matchAt => (read.background l sign j t (keep t ht) ht matchAt).trans
        ((backB _ l sign j t (keep t ht) matchAt).trans (trunc.2 l sign j t ht (keep t ht) matchAt).symm)⟩
    · obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
      exact same ▸ rates t ht
    · intro d word z here there
      rw [read.cutoff i d word z]
      exact agree rule.top i d word z (read.cutoffDomain i d ▸ here) there

end Occurrence

set_option maxHeartbeats 3200000 in
/-- The short reply reads the operands on the literal working cut of the
same admitted family. Source: `03-separation.tex:91–112,149–205`;
`04-calculus.tex:42–77,95–127,223–241,291–313,409–429`. -/
theorem formationShortReply (rule : ListRule V Y G Z g) {S : PreparedListAnswers V Y G LaterAsk}
    (short : S.ShortWindows) (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, rule.PaidAt (S.working a) (items e) (pick e))
    (controlled : ∀ e, rule.ControlledAt (S.working a) (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    (reference : ControlledPacketTests F b (S.admission a) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
      (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
      (chosen : ∀ e, rule.ChosenCutsAt (S.working a) (S.On a) (S.cuts a) (items e) (pick e) (cuts e))
      (δ : ℝ), 0 < δ →
        ListReplyWithin (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b)
          A (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
          (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) := by
  dsimp only
  intro seed lifts cuts chosen δ hδ
  let fit := refines_replyReference (S.working a).controls (S.reserve_nonnegative a)
  let A₀ := reference.weaken fit rfl
  let H₀ : RateThreshold m := ⟨[]⟩
  let growRef : OrdinaryRoomGrowth reference.test H₀ :=
    ordinaryRoomGrowth_nil_of_first_vertical reference (firstVerticalComparison_of_derivativeTaylor reference)
  let growA : OrdinaryRoomGrowth A₀.test H₀ :=
    ordinaryRoomGrowth_nil_of_first_vertical A₀ (firstVerticalComparison_of_derivativeTaylor A₀)
  let numerical := rateGapInput reference H₀ CommonFar.nil growRef
  let A := numerical.weaken fit rfl
  have rates : CommonFar A A.threshold := rateGapInput_rates reference CommonFar.nil growRef
  have numericalCarried : V.carrier.Carries numerical :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have numericalAngular : A.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have numericalAtWorking : V.carrier.Carries A := CarriedFamily.weaken numericalCarried fit (fun _ => rfl)
  classical
  letI := rule.slots
  letI : Nonempty rule.Slot := ⟨rule.top⟩
  obtain ⟨u, ⟨enc⟩⟩ : ∃ u, Nonempty (Fin (N + 1) × rule.Slot ≃ Fin (u + 1)) := by
    obtain ⟨u, card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Fin (N + 1) × rule.Slot))
    exact ⟨u, ⟨Fintype.equivFinOfCardEq card⟩⟩
  let member (c : Fin (N + 1) × rule.Slot) : Fin v := rule.member (pick c.1) c.2
  let index (x : Fin (u + 1)) : Fin v := member (enc.symm x)
  choose src srcLift answer using fun e =>
    rule.occurrenceAt (S.working a) (S.On a) (S.cuts a) (S.cuts_canonical a)
      (fun x hx => (S.fits a x hx).1) (pick e) (items e) (paid e) (controlled e) index A numericalAngular numericalAtWorking rates (seed e) (cuts e)
      (chosen e)
  let flags (x : Fin (u + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index x)).core ((A.withItems ((S.working a).items (index x))).test i) :=
    flagWithItems (S := items (enc.symm x).1) (src (enc.symm x).1 (enc.symm x).2 i)
  have place (c) : index (enc c) = member c := congrArg member (enc.symm_apply_apply c)
  have used : S.On a (range index) := S.on_subset a _ _
    (by rintro _ ⟨x, rfl⟩; exact ⟨(enc.symm x).1, (enc.symm x).2, rfl⟩) on
  have flagLift (e x i) : (flags x i).lift = (seed e i).lift := (srcLift _ _ i).trans (lifts _ e i)
  obtain ⟨B, liftB, cutoffB, truncB, backB, growthB, far, farRates, farReady, columnsB⟩ :=
    short.reply a index used ι numerical angular numericalCarried flags (fun x y i => (flagLift 0 x i).trans (flagLift 0 y i).symm) δ hδ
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
  have onNumerical : ListReplyWithin (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b)
      A (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) := by
    refine ⟨J, memberLift, memberCutoff, memberCuts, memberBackground, fun e => (M e).growth,
      ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
      fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
    have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
    exact (raised e).column i u fun x => columnsB x i u after before good
  exact ListReplyWithin.of_rates (W := (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b))
    (A := A₀) (H := H₀) (rates := CommonFar.nil) (growth := growA) onNumerical

#print axioms occurrenceAt
#print axioms formationShortReply

end Hilbert16.CleanRoom.JointGrowth.ListRule
