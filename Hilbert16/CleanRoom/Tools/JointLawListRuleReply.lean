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
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # The joint reply of a longer list, at own demands

An answered request replies on lists with repetitions. Every occurrence of the new scalar gets its own occurrences of
the operands, at the cutoffs which are supplied for this occurrence. One reply on this longer list gives the reply for
the new scalar and the other members on the same family, each at its own demands.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,245–354,356–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The retained determinations at other finite demands. -/
def flagWithItems {K : PacketCore Tag F n b} {O S S' : PacketRequest m n k b} {T : PacketTest F n b O}
    (E : PacketFlagEvaluation K (T.withItems S)) : PacketFlagEvaluation K (T.withItems S') := { E with }

namespace ListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : ListRule V Y G Z g) (S : ListAnswers V Y G)

/-- The background truncation of one member of the answer, read in the atlas of the new scalar. -/
private theorem movedCut_congr {a : S.Answer} {x y : Fin v} (h : x = y) (hx : S.On a {x}) (hy : S.On a {y}) (l : Fin m)
    (sign : Bool) (j : Fin m) (t : TransitionRequest m) (tx : t ∈ ((S.working a).member x).transitions)
    (ty : t ∈ ((S.working a).member y).transitions) (matchAt : t.Matches sign j 0) :
    moveCut (sameAtlas (Y x) Z) ((S.cuts a x hx).backgroundTruncation l sign j t tx matchAt) =
      moveCut (sameAtlas (Y y) Z) ((S.cuts a y hy).backgroundTruncation l sign j t ty matchAt) := by
  subst h
  rfl

variable {S}

set_option maxHeartbeats 1600000 in
/-- One occurrence of a member of the longer list: its determinations supply those of the members which it reads, and
estimates of these members give its own estimates with the chosen truncations.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–354,407–429`. -/
theorem occurrence (a : S.Answer) (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : rule.Paid S a R q)
    (controlled : rule.Controlled S a q R) {u : ℕ}
    (index : Fin (u + 1) → Fin v) {ι : Type} (A : ControlledPacketTests F b (S.working a).controls ι)
    (angular : A.InAngularRooms) (carried : V.carrier.Carries A) (rates : CommonFar A A.threshold)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y Z q).core ((A.withItems R).test i))
    (w : WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)) (chosen : rule.Cuts S a R q w) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (rule.member q o)).core ((A.withItems R).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (B : OwnEstimates ((S.working a).select index) A fun x => Y (index x)) (place : rule.Slot → Fin (u + 1))
        (at_o : ∀ o, index (place o) = rule.member q o) (single : ∀ x, S.On a {index x}),
        (∀ x i, (B.evaluation x i).lift = (E i).lift) →
        (∀ x Q, Q.Refines ((S.working a).member (index x)) →
          PacketLabelGrowth (A.withItems ((S.working a).items (index x))) (B.evaluation x) Q (G (index x) Q)) →
        (∀ x t ht, ((B.bounds x).transition t ht).truncation = (S.cuts a (index x) (single x)).truncation t ht) →
        (∀ x l sign j t ht matchAt, ((B.bounds x).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a (index x) (single x)).backgroundTruncation l sign j t ht matchAt) →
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
      rule.reply (W := (S.working a).select index) A angular carried R controlled.1 controlled.2 E
    refine ⟨src, lifts, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    obtain ⟨cut, M, cutRates, names, liftM, cutoffM, main, back⟩ := answer (fun x => Y (index x)) B place
      (fun o => congrArg Y (at_o o)) rates (fun x y i => (liftB x i).trans (liftB y i).symm) (liftB (place rule.top))
      (fun x => G (index x)) growthB (fun o => congrArg G (at_o o))
      (fun o => by
        have h := paid o
        change (rule.need (rule.operand o) R).Refines ((S.working a).member (index (place o)))
        rw [show index (place o) = rule.operand o from at_o o]
        exact h)
      (fun o i => agree o i) (fun o t ht => by rw [truncB]; exact S.cuts_canonical a _ (single (place o)) t _)
      (fun x => And.left (S.fits a (index x) (single x)).1)
    refine ⟨cut, M, cutRates, names, liftM, cutoffM, fun t ht => (main t ht).trans (chosen.1 t ht).symm,
      fun l sign j t ht matchAt => ?_⟩
    have second := chosen.2
    rcases h : rule.backgrounds with _ | o
    · simp only [h] at back second
      exact (back l sign j t ht matchAt).trans (second l sign j t ht matchAt).symm
    · simp only [h] at back second
      have on : S.On a {rule.operand o} := by
        have h' := single (place o)
        rwa [show index (place o) = rule.operand o from at_o o] at h'
      have inOperand : t ∈ ((S.working a).member (rule.operand o)).transitions := paid.transition o ht
      have inPlace : t ∈ ((S.working a).member (index (place o))).transitions := by
        rw [show index (place o) = rule.operand o from at_o o]
        exact inOperand
      rw [back l sign j t ht inPlace matchAt, backB (place o) l sign j t inPlace matchAt,
        second on l sign j t ht inOperand matchAt]
      exact movedCut_congr S (at_o o) (single (place o)) on l sign j t inPlace inOperand matchAt
  · refine ⟨fun _ => E, fun _ _ => rfl, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    have at_x : index (place rule.top) = x := at_o rule.top
    subst x
    let own := ListMember.own B (cut := B.threshold) (fun _ _ h => h) (place rule.top) (growthB (place rule.top))
    obtain ⟨M, read⟩ := own.restrict (S' := R) paid
    have keep : ∀ t ∈ R.transitions, t ∈ ((S.working a).items (index (place rule.top))).transitions :=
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

variable (S)

set_option maxHeartbeats 1600000 in
/-- The reply of the longer list on a family with rate and gap comparisons.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,245–354,407–429`. -/
theorem extendedReply_of_rates (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) fun _ => (S.good a).sets δ := by
  classical
  letI := rule.slots
  letI : Nonempty rule.Slot := ⟨rule.top⟩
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
    S.reply a index used ι A angular carried flags (fun x y i => (flagLift 0 x i).trans (flagLift 0 y i).symm) δ hδ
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

/-- The reply of the longer list on every carried family in the angular rooms.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,245–354,407–429`. -/
theorem extendedReply (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) fun _ => (S.good a).sets δ := by
  obtain ⟨K, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  exact (rule.extendedReply_of_rates S a pick items paid controlled on
    (rateGapInput A K rates regular) angular ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
    (rateGapInput_rates A rates regular) seed lifts cuts chosen δ hδ).of_rates

end ListRule

#print axioms ListRule.occurrence
#print axioms ListRule.extendedReply_of_rates
#print axioms ListRule.extendedReply

end Hilbert16.CleanRoom.JointGrowth


namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

namespace PreparedListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : PreparedListRule V Y G Z g)
  (S : PreparedListAnswers V Y G)

/-- The members which an occurrence reads: the operands of the new scalar, or the member itself. -/
def member : Option (Fin v) → rule.Slot → Fin v
  | some x, _ => x
  | none, o => rule.operand o

/-- The demands of an occurrence are paid by the answer: the demands of an old member are among its demands in the
answer, and the operands of the new scalar have the prepared demands. Source: `04-calculus.tex:46–77,245–354`. -/
def Paid (a : S.Answer) (items : PacketRequest m n k b) : Option (Fin v) → Prop
  | some x => ((S.working a).controls.withItems items).Refines ((S.working a).member x)
  | none => ∀ o, (rule.need (rule.operand o) items).Refines ((S.working a).member (rule.operand o))

/-- The controls of the answer pay what the rule asks of the demands of the new scalar: the side weight at least the
rule's, and the angles at the owning bands of their transitions at most the rule's ceilings.
Source: `04-calculus.tex:299–303,526–532`. -/
def Controlled (a : S.Answer) : Option (Fin v) → PacketRequest m n k b → Prop
  | some _, _ => True
  | none, R => rule.side R ≤ (S.working a).controls.minimumSideWeight ∧
      ∀ t ∈ R.transitions, (S.working a).controls.maximumJoinEpsilon t.band ≤ rule.ceil R t.band

/-- The transitions of the new scalar are among those of each operand. -/
theorem Paid.transition {rule : PreparedListRule V Y G Z g} {S : PreparedListAnswers V Y G} {a : S.Answer} {items : PacketRequest m n k b}
    (paid : rule.Paid S a items none) (o : rule.Slot) {t : TransitionRequest m} (h : t ∈ items.transitions) :
    t ∈ ((S.working a).member (rule.operand o)).transitions :=
  ((rule.need_pays _ _).refines.trans (paid o)).2.2.2.2.2.2.1 t h

/-- The truncations of a member of the longer list: those of the answer for the old members, and those of the rule for
the new scalar. Source: `03-separation.tex:132–147`; `04-calculus.tex:141–158,291–354`. -/
def Cuts (a : S.Answer) (items : PacketRequest m n k b) :
    ∀ q, WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems items) → Prop
  | some x, c => ∀ h : S.On a {x}, (∀ t ht ht', c.truncation t ht = (S.cuts a x h).truncation t ht') ∧
      ∀ l sign j t ht ht' matchAt, c.backgroundTruncation l sign j t ht matchAt =
        (S.cuts a x h).backgroundTruncation l sign j t ht' matchAt
  | none, c => (∀ t ht, c.truncation t ht = sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
      match rule.backgrounds with
      | none => ∀ l sign j t ht matchAt, c.backgroundTruncation l sign j t ht matchAt =
          sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
      | some o => ∀ h : S.On a {rule.operand o}, ∀ l sign j t ht ht' matchAt,
          c.backgroundTruncation l sign j t ht matchAt = moveCut (sameAtlas (Y (rule.operand o)) Z)
            ((S.cuts a (rule.operand o) h).backgroundTruncation l sign j t ht' matchAt)

/-- The background truncation of one member of the answer, read in the atlas of the new scalar. -/
private theorem movedCut_congr {a : S.Answer} {x y : Fin v} (h : x = y) (hx : S.On a {x}) (hy : S.On a {y}) (l : Fin m)
    (sign : Bool) (j : Fin m) (t : TransitionRequest m) (tx : t ∈ ((S.working a).member x).transitions)
    (ty : t ∈ ((S.working a).member y).transitions) (matchAt : t.Matches sign j 0) :
    moveCut (sameAtlas (Y x) Z) ((S.cuts a x hx).backgroundTruncation l sign j t tx matchAt) =
      moveCut (sameAtlas (Y y) Z) ((S.cuts a y hy).backgroundTruncation l sign j t ty matchAt) := by
  subst h
  rfl

variable {S}

set_option maxHeartbeats 1600000 in
/-- One occurrence of a member of the longer list: its determinations supply those of the members which it reads, and
estimates of these members give its own estimates with the chosen truncations.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–354,407–429`. -/
theorem occurrence (a : S.Answer) (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : rule.Paid S a R q)
    (controlled : rule.Controlled S a q R) {u : ℕ}
    (index : Fin (u + 1) → Fin v) {ι : Type} {W : PacketRequest m n k b}
    (B : ControlledPacketTests F b W ι) (angular : B.InAngularRooms) (carried : V.carrier.Carries B)
    (readFit : (S.working a).controls.Refines W) (order : (S.working a).controls.taylorOrder = W.taylorOrder)
    (ruleFit : q = none → (replyReferenceRequest (S.working a).controls (rule.reserve R)
      (rule.reserve_nonnegative R)).Refines W) :
    let A := B.weaken readFit order
    ∀ (rates : CommonFar A A.threshold)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y Z q).core ((A.withItems R).test i))
    (w : WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)) (chosen : rule.Cuts S a R q w),
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (rule.member q o)).core ((A.withItems R).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (B : OwnEstimates ((S.working a).select index) A fun x => Y (index x)) (place : rule.Slot → Fin (u + 1))
        (at_o : ∀ o, index (place o) = rule.member q o) (single : ∀ x, S.On a {index x}),
        (∀ x i, (B.evaluation x i).lift = (E i).lift) →
        (∀ x Q, Q.Refines ((S.working a).member (index x)) →
          PacketLabelGrowth (A.withItems ((S.working a).items (index x))) (B.evaluation x) Q (G (index x) Q)) →
        (∀ x t ht, ((B.bounds x).transition t ht).truncation = (S.cuts a (index x) (single x)).truncation t ht) →
        (∀ x l sign j t ht matchAt, ((B.bounds x).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a (index x) (single x)).backgroundTruncation l sign j t ht matchAt) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg (fun x => (Y x).core) (at_o o)) (B.evaluation (place o) i))
          (src o i)) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut (extendedList Y Z q) R (extendedGrowth G g q)),
          CommonFar A cut ∧ (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
          ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
            w.backgroundTruncation l sign j t ht matchAt := by
  classical
  dsimp only
  intro rates E w chosen
  let A := B.weaken readFit order
  rcases q with _ | x
  · let fit := ruleFit rfl
    let reference := B.weaken fit order
    have read_eq : reference.weaken
        (refines_replyReference ((S.working a).select index).controls (rule.reserve_nonnegative R)) rfl = A :=
      family_weaken_trans B (refines_replyReference (S.working a).controls (rule.reserve_nonnegative R)) fit rfl order
    have reply := rule.reply (W := (S.working a).select index) R reference
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl))
    simp only [ListRequest.select] at read_eq reply
    rw [read_eq] at reply
    obtain ⟨src, lifts, answer⟩ := reply controlled.1 controlled.2 E
    refine ⟨src, lifts, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    obtain ⟨cut, M, cutRates, names, liftM, cutoffM, main, back⟩ := answer (fun x => Y (index x)) B place
      (fun o => congrArg Y (at_o o)) rates (fun x y i => (liftB x i).trans (liftB y i).symm) (liftB (place rule.top))
      (fun x => G (index x)) growthB (fun o => congrArg G (at_o o))
      (fun o => by
        have h := paid o
        change (rule.need (rule.operand o) R).Refines ((S.working a).member (index (place o)))
        rw [show index (place o) = rule.operand o from at_o o]
        exact h)
      (fun o i => agree o i) (fun o t ht =>
        (congrArg PrefixTruncation.terms (truncB (place o) t ht)).trans (S.cuts_canonical a _ (single (place o)) t ht))
      (fun x => And.left (S.fits a (index x) (single x)).1)
    refine ⟨cut, M, cutRates, names, liftM, cutoffM, fun t ht => (main t ht).trans (chosen.1 t ht).symm,
      fun l sign j t ht matchAt => ?_⟩
    have second := chosen.2
    rcases h : rule.backgrounds with _ | o
    · simp only [h] at back second
      exact (back l sign j t ht matchAt).trans (second l sign j t ht matchAt).symm
    · simp only [h] at back second
      have on : S.On a {rule.operand o} := by
        have h' := single (place o)
        rwa [show index (place o) = rule.operand o from at_o o] at h'
      have inOperand : t ∈ ((S.working a).member (rule.operand o)).transitions := paid.transition o ht
      have inPlace : t ∈ ((S.working a).member (index (place o))).transitions := by
        rw [show index (place o) = rule.operand o from at_o o]
        exact inOperand
      exact (back l sign j t ht inPlace matchAt).trans
        ((congrArg (moveCut (sameAtlas (Y (index (place o))) Z))
          (backB (place o) l sign j t inPlace matchAt)).trans
          ((movedCut_congr S (at_o o) (single (place o)) on l sign j t inPlace inOperand matchAt).trans
            (second on l sign j t ht inOperand matchAt).symm))
  · refine ⟨fun _ => E, fun _ _ => rfl, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    have at_x : index (place rule.top) = x := at_o rule.top
    subst x
    let own := ListMember.own B (cut := B.threshold) (fun _ _ h => h) (place rule.top) (growthB (place rule.top))
    obtain ⟨M, read⟩ := own.restrict (S' := R) paid
    have keep : ∀ t ∈ R.transitions, t ∈ ((S.working a).items (index (place rule.top))).transitions :=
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

variable (S)

set_option maxHeartbeats 1600000 in
/-- The reply of the longer list on a family with rate and gap comparisons.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,245–354,407–429`. -/
theorem extendedReply_of_rates (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    {W : PacketRequest m n k b} (B : ControlledPacketTests F b W ι)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B)
    (oldFit : (S.admission a).Refines W) (order : (S.working a).controls.taylorOrder = W.taylorOrder)
    (ruleFit : ∀ e, pick e = none → (replyReferenceRequest (S.working a).controls (rule.reserve (items e))
      (rule.reserve_nonnegative (items e))).Refines W) :
    let A := B.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans oldFit) order
    ∀ (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ),
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) fun _ => (S.good a).sets δ := by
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
    rule.occurrence a (pick e) (items e) (paid e) (controlled e) index B angular carried fit order (ruleFit e) rates (seed e) (cuts e)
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
  have reply := S.reply a index used ι reference
    (ControlledPacketTests.InAngularRooms.of_refines oldFit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried oldFit (fun _ => rfl))
  dsimp only at reply
  rw [read_eq] at reply
  obtain ⟨old, liftB, cutoffB, truncB, backB, growthB, far, farRates, farReady, columnsB⟩ :=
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
  choose cut M cutRates names memberLift memberCutoff memberCuts memberBackground using fun e =>
    answer e old (fun o => enc (e, o)) (fun o => place (e, o))
      (fun x => S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self x)) used)
      (fun x i => by rw [liftB]; exact flagLift e x i) growthB truncB backB fun o i => agree e o i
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
  refine ⟨J, memberLift, memberCutoff, memberCuts, memberBackground, fun e => (M e).growth,
    ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  exact (raised e).column i u fun x => columnsB x i u after before good

end PreparedListRule

#print axioms PreparedListRule.occurrence
#print axioms PreparedListRule.extendedReply_of_rates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
