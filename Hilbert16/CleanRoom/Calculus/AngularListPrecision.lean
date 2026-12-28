import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Keep the actual precision in an extended list reply -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

namespace ListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : ListRule V Y G Z g) (S : ListAnswers V Y G)

/-- The rates paid by a rule at the actual working demands of its operands. -/
abbrev ReplyPrecision := PacketRequest m n k b → (rule.Slot → PacketRequest m n k b) →
  (rule.Slot → ℝ) → (rule.Slot → ℝ) → ℝ × ℝ

/-- The reply at the exact truncations with chosen lower bounds for the operand rates. -/
def ReplyWithPrecision (precision : rule.ReplyPrecision) : Prop :=
  ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (A : ControlledPacketTests F b W.controls ι),
      A.InAngularRooms → V.carrier.Carries A →
      ∀ S : PacketRequest m n k b, rule.side S ≤ W.controls.minimumSideWeight →
      (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ rule.ceil S t.band) →
      ∀ E : ∀ i, PacketFlagEvaluation Z.core ((A.withItems S).test i),
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (rule.operand o)).core ((A.withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (L : Fin u → FrameAtom C) (B : OwnEstimates W A L) (place : rule.Slot → Fin u)
        (same : ∀ o, L (place o) = Y (rule.operand o)), CommonFar A A.threshold →
        (∀ e e' i, (B.evaluation e i).lift = (B.evaluation e' i).lift) →
        (∀ i, (B.evaluation (place rule.top) i).lift = (E i).lift) →
        ∀ G' : Fin u → PacketRequest m n k b → ℝ, (∀ e Q, Q.Refines (W.member e) →
          PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G' e Q)) →
        (∀ o, G' (place o) = G (rule.operand o)) →
        (∀ o, (rule.need (rule.operand o) S).Refines (W.member (place o))) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg FrameAtom.core (same o)) (B.evaluation (place o) i))
          (src o i)) →
        (∀ o t ht, ((B.bounds (place o)).transition t ht).truncation.terms =
          (sourcePrefixTruncation (L (place o)).core.tree t.sign t.band t.prefixValues t.budget).terms) →
        (∀ e sign (α : PacketLabel m) (h : α.1 = Fin.last m),
          PacketRequest.NewLabel (L e).core (PacketRequest.empty W.controls.ordinary)
            { W.member e with ordinaryDomainRequirements := [] } sign α →
          closure W.controls.ordinary.larger ⊆ ((L e).core.coefficient sign (α.terminalExponent h)).domain) →
        ∀ source join : rule.Slot → ℝ,
          (∀ o, source o ≤ (B.bounds (place o)).sourcePrecision ∧ join o ≤ (B.bounds (place o)).joinPrecision) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut Z S g), CommonFar A cut ∧
          ((precision S (fun o => W.member (place o)) source join).1 ≤ M.bounds.sourcePrecision ∧
            (precision S (fun o => W.member (place o)) source join).2 ≤ M.bounds.joinPrecision) ∧
          (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation =
            sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
          (match rule.backgrounds with
          | none => ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
              sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
          | some o => ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
              moveCut (sameAtlas (L (place o)) Z)
                ((B.bounds (place o)).background_transition l sign j t ht' matchAt).truncation)

/-- The background truncation of one member of the answer, read in the atlas of the new scalar. -/
private theorem movedCut_congr {a : S.Answer} {x y : Fin v} (h : x = y) (hx : S.On a {x}) (hy : S.On a {y}) (l : Fin m)
    (sign : Bool) (j : Fin m) (t : TransitionRequest m) (tx : t ∈ ((S.working a).member x).transitions)
    (ty : t ∈ ((S.working a).member y).transitions) (matchAt : t.Matches sign j 0) :
    moveCut (sameAtlas (Y x) Z) ((S.cuts a x hx).backgroundTruncation l sign j t tx matchAt) =
      moveCut (sameAtlas (Y y) Z) ((S.cuts a y hy).backgroundTruncation l sign j t ty matchAt) := by
  subst h
  rfl

variable {S}

/-- The rates of an occurrence of the longer list. The old members keep their
rates, and the new scalar reads those of its operands at their working demands. -/
def occurrencePrecision (a : S.Answer) (precision : rule.ReplyPrecision)
    (q : Option (Fin v)) (R : PacketRequest m n k b) (source join : Fin v → ℝ) : ℝ × ℝ :=
  match q with
  | none => precision R (fun o => (S.working a).member (rule.operand o))
      (fun o => source (rule.operand o)) (fun o => join (rule.operand o))
  | some e => (source e, join e)

set_option maxHeartbeats 1600000 in
/-- One occurrence of a member of the longer list: its determinations supply those of the members which it reads, and
estimates of these members give its own estimates with the chosen truncations.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–354,407–429`. -/
theorem occurrence_with_precision {precision : rule.ReplyPrecision}
    (reply : rule.ReplyWithPrecision precision) (source join : Fin v → ℝ) (a : S.Answer) (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : rule.Paid S a R q)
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
        (∀ x, source (index x) ≤ (B.bounds x).sourcePrecision ∧ join (index x) ≤ (B.bounds x).joinPrecision) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut (extendedList Y Z q) R (extendedGrowth G g q)),
          CommonFar A cut ∧
          ((rule.occurrencePrecision a precision q R source join).1 ≤ M.bounds.sourcePrecision ∧
            (rule.occurrencePrecision a precision q R source join).2 ≤ M.bounds.joinPrecision) ∧ (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
          ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
            w.backgroundTruncation l sign j t ht matchAt := by
  classical
  rcases q with _ | x
  · obtain ⟨src, lifts, answer⟩ :=
      reply (W := (S.working a).select index) A angular carried R controlled.1 controlled.2 E
    refine ⟨src, lifts, fun B place at_o single liftB growthB truncB backB agree floors => ?_⟩
    obtain ⟨cut, M, cutRates, paidRates, names, liftM, cutoffM, main, back⟩ := answer (fun x => Y (index x)) B place
      (fun o => congrArg Y (at_o o)) rates (fun x y i => (liftB x i).trans (liftB y i).symm) (liftB (place rule.top))
      (fun x => G (index x)) growthB (fun o => congrArg G (at_o o))
      (fun o => by
        have h := paid o
        change (rule.need (rule.operand o) R).Refines ((S.working a).member (index (place o)))
        rw [show index (place o) = rule.operand o from at_o o]
        exact h)
      (fun o i => agree o i) (fun o t ht => by rw [truncB]; exact S.cuts_canonical a _ (single (place o)) t _)
      (fun x => And.left (S.fits a (index x) (single x)).1)
      (fun o => source (index (place o))) (fun o => join (index (place o))) (fun o => floors (place o))
    have outputRates : (rule.occurrencePrecision a precision none R source join).1 ≤ M.bounds.sourcePrecision ∧
        (rule.occurrencePrecision a precision none R source join).2 ≤ M.bounds.joinPrecision := by
      simpa only [occurrencePrecision, ListRequest.member, ListRequest.select, at_o, member] using paidRates
    refine ⟨cut, M, cutRates, outputRates, names, liftM, cutoffM, fun t ht => (main t ht).trans (chosen.1 t ht).symm,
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
  · refine ⟨fun _ => E, fun _ _ => rfl, fun B place at_o single liftB growthB truncB backB agree floors => ?_⟩
    have at_x : index (place rule.top) = x := at_o rule.top
    subst x
    let own := ListMember.own B (cut := B.threshold) (fun _ _ h => h) (place rule.top) (growthB (place rule.top))
    obtain ⟨M, read, sourceRate, joinRate⟩ := ListMember.restrict_with_precision (S' := R) own paid
    have keep : ∀ t ∈ R.transitions, t ∈ ((S.working a).items (index (place rule.top))).transitions :=
      paid.2.2.2.2.2.2.1
    have trunc := chosen (single (place rule.top))
    have outputRates :
        (rule.occurrencePrecision a precision (some (index (place rule.top))) R source join).1 ≤ M.bounds.sourcePrecision ∧
        (rule.occurrencePrecision a precision (some (index (place rule.top))) R source join).2 ≤ M.bounds.joinPrecision := by
      rw [sourceRate, joinRate]
      exact floors (place rule.top)
    refine ⟨B.threshold, M, fun d hd => ?_, outputRates, B.threshold_expressions, fun i => (read.lift i).trans (liftB _ i), fun i => ?_,
      fun t ht => (read.transition t (keep t ht) ht).trans ((truncB _ t (keep t ht)).trans (trunc.1 t ht (keep t ht)).symm),
      fun l sign j t ht matchAt => (read.background l sign j t (keep t ht) ht matchAt).trans
        ((backB _ l sign j t (keep t ht) matchAt).trans (trunc.2 l sign j t ht (keep t ht) matchAt).symm)⟩
    · obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
      exact same ▸ rates t ht
    · intro d word z here there
      rw [read.cutoff i d word z]
      exact agree rule.top i d word z (read.cutoffDomain i d ▸ here) there

variable (S)

/-- Extend a measured list using the same good windows for every operand.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,223–241,245–354`. -/
theorem extendedReplyWithin_of_rates_with_precision {precision : rule.ReplyPrecision}
    (reply : rule.ReplyWithPrecision precision) (source join : Fin v → ℝ) (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (rates : CommonFar A A.threshold) {width : ℝ}
    (oldReply : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
      (flags : ∀ e i, PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (flags e i).lift = (flags e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ∃ B : OwnEstimates ((S.working a).select index) A (fun e => Y (index e)),
        (∀ e, source (index e) ≤ (B.bounds e).sourcePrecision ∧ join (index e) ≤ (B.bounds e).joinPrecision) ∧
        ListReplyWithinAt ((S.working a).select index) A (fun e => Y (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
          flags (fun e => G (index e)) (fun _ => (S.good a).sets δ) width B)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ J : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
        (fun e => extendedList Y Z (pick e)),
      (∀ e, (rule.occurrencePrecision a precision (pick e) (items e) source join).1 ≤ (J.bounds e).sourcePrecision ∧
        (rule.occurrencePrecision a precision (pick e) (items e) source join).2 ≤ (J.bounds e).joinPrecision) ∧
      ListReplyWithinAt (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
        (fun e => extendedList Y Z (pick e)) cuts seed (fun e => extendedGrowth G g (pick e))
        (fun _ => (S.good a).sets δ) width J := by
  classical
  letI := rule.slots
  letI : Nonempty rule.Slot := ⟨rule.top⟩
  obtain ⟨u, ⟨enc⟩⟩ : ∃ u, Nonempty (Fin (N + 1) × rule.Slot ≃ Fin (u + 1)) := by
    obtain ⟨u, card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Fin (N + 1) × rule.Slot))
    exact ⟨u, ⟨Fintype.equivFinOfCardEq card⟩⟩
  let member (c : Fin (N + 1) × rule.Slot) : Fin v := rule.member (pick c.1) c.2
  let index (x : Fin (u + 1)) : Fin v := member (enc.symm x)
  choose src srcLift answer using fun e =>
    rule.occurrence_with_precision (precision := precision) (@reply) source join a (pick e) (items e) (paid e) (controlled e) index A angular carried rates (seed e) (cuts e)
      (chosen e)
  let flags (x : Fin (u + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index x)).core ((A.withItems ((S.working a).items (index x))).test i) :=
    flagWithItems (S := items (enc.symm x).1) (src (enc.symm x).1 (enc.symm x).2 i)
  have place (c) : index (enc c) = member c := congrArg member (enc.symm_apply_apply c)
  have used : S.On a (range index) := S.on_subset a _ _
    (by rintro _ ⟨x, rfl⟩; exact ⟨(enc.symm x).1, (enc.symm x).2, rfl⟩) on
  have flagLift (e x i) : (flags x i).lift = (seed e i).lift := (srcLift _ _ i).trans (lifts _ e i)
  obtain ⟨B, precisionB, liftB, cutoffB, truncB, backB, growthB, far, farRates, farReady, columnsB⟩ :=
    oldReply index used flags (fun x y i => (flagLift 0 x i).trans (flagLift 0 y i).symm) δ hδ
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
  choose cut M cutRates memberRates names memberLift memberCutoff memberCuts memberBackground using fun e =>
    answer e B (fun o => enc (e, o)) (fun o => place (e, o))
      (fun x => S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self x)) used)
      (fun x i => by rw [liftB]; exact flagLift e x i) growthB truncB backB (fun o i => agree e o i) precisionB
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
  refine ⟨J, memberRates, memberLift, memberCutoff, memberCuts, memberBackground, fun e => (M e).growth,
    ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  exact (raised e).column i u fun x => columnsB x i u after before good


theorem extendedReply_of_rates_with_precision {precision : rule.ReplyPrecision}
    (reply : rule.ReplyWithPrecision precision) (source join : Fin v → ℝ) (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (paid : ∀ e, rule.Paid S a (items e) (pick e))
    (controlled : ∀ e, rule.Controlled S a (pick e) (items e))
    (on : S.On a {x | ∃ e o, rule.member (pick e) o = x}) {ι : Type}
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (rates : CommonFar A A.threshold) (oldReply : S.ReplyWithPrecisionOn a A source join)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, rule.Cuts S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ListReplyWithPrecision (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) (fun _ => (S.good a).sets δ)
      (fun e => (rule.occurrencePrecision a precision (pick e) (items e) source join).1)
      (fun e => (rule.occurrencePrecision a precision (pick e) (items e) source join).2) := by
  exact rule.extendedReplyWithin_of_rates_with_precision S (precision := precision) (@reply) source join a pick
    items paid controlled on A angular carried rates (width := (S.working a).controls.safeIntervalLength)
    (@oldReply) seed lifts cuts chosen δ hδ

#print axioms extendedReplyWithin_of_rates_with_precision
#print axioms extendedReply_of_rates_with_precision

end ListRule

end Hilbert16.CleanRoom.JointGrowth
