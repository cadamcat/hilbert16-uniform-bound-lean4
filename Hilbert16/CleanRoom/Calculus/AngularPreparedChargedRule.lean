import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChargeRestriction
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedList
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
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
/-! # Charged occurrences of a prepared list rule

The new occurrence reads its operands on the actual earlier reference.
Each retained occurrence keeps the physical charges of its own sources.
Source: 04-calculus.tex:42–77,95–158,223–241,245–354,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

namespace PreparedListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : PreparedListRule V Y G Z g)
  (S : PreparedListAnswers V Y G)

/-- At the given charges the rule supplies the same cuts and its prescribed seam rate. -/
def ReplyAtCharges (oldCharge : ∀ e, PacketAtom (Y e).core → ℝ) (oldJoin : Fin v → ℝ)
    (charge : PacketAtom Z.core → ℝ) (join : ℝ) : Prop := ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (S : PacketRequest m n k b)
      (reference : ControlledPacketTests F b
        (replyReferenceRequest W.controls (rule.reserve S) (rule.reserve_nonnegative S)) ι),
      reference.InAngularRooms → V.carrier.Carries reference →
      let A := reference.weaken (refines_replyReference W.controls (rule.reserve_nonnegative S)) rfl
      rule.side S ≤ W.controls.minimumSideWeight →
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
        (∀ o, HasAtomSourceCharge (B.bounds (place o)).toUniformPacketBounds
          (fun atom => oldCharge (rule.operand o) (cast (congrArg (fun a => PacketAtom a.core) (same o)) atom))) →
        (∀ o, oldJoin (rule.operand o) ≤ (B.bounds (place o)).joinPrecision) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut Z S g), CommonFar A cut ∧
          HasAtomSourceCharge M.bounds.toUniformPacketBounds charge ∧ join ≤ M.bounds.joinPrecision ∧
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

/-- The selected old occurrence keeps its own charge. -/
def occurrenceCharge (oldCharge : ∀ e, PacketAtom (Y e).core → ℝ) (charge : PacketAtom Z.core → ℝ) :
    ∀ q : Option (Fin v), PacketAtom (extendedList Y Z q).core → ℝ
  | none => charge
  | some e => oldCharge e

/-- The seam of the requested occurrence. -/
def occurrenceJoin (oldJoin : Fin v → ℝ) (join : ℝ) : Option (Fin v) → ℝ
  | none => join
  | some e => oldJoin e

private theorem movedChargedCut_congr {a : S.Answer} {x y : Fin v} (h : x = y) (hx : S.On a {x}) (hy : S.On a {y}) (l : Fin m)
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
theorem occurrence_atCharges
    {oldCharge : ∀ e, PacketAtom (Y e).core → ℝ} {oldJoin : Fin v → ℝ}
    {charge : PacketAtom Z.core → ℝ} {join : ℝ}
    (production : rule.ReplyAtCharges oldCharge oldJoin charge join) (a : S.Answer) (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : rule.Paid S a R q)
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
        (∀ x, HasAtomSourceCharge (B.bounds x).toUniformPacketBounds (oldCharge (index x))) →
        (∀ x, oldJoin (index x) ≤ (B.bounds x).joinPrecision) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut (extendedList Y Z q) R (extendedGrowth G g q)),
          CommonFar A cut ∧
          HasAtomSourceCharge M.bounds.toUniformPacketBounds (occurrenceCharge oldCharge charge q) ∧
          occurrenceJoin oldJoin join q ≤ M.bounds.joinPrecision ∧ (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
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
    have reply := production (W := (S.working a).select index) R reference
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl))
    simp only [ListRequest.select] at read_eq reply
    rw [read_eq] at reply
    obtain ⟨src, lifts, answer⟩ := reply controlled.1 controlled.2 E
    refine ⟨src, lifts, fun B place at_o single liftB growthB truncB backB agree charges joins => ?_⟩
    have atOperand (o : rule.Slot) : index (place o) = rule.operand o := at_o o
    have transported (x y : Fin v) (eq : x = y) (a : PacketAtom (Y x).core) :
        oldCharge x a = oldCharge y (cast (congrArg (fun e => PacketAtom (Y e).core) eq) a) := by
      subst y
      rfl
    obtain ⟨cut, M, cutRates, charged, joined, names, liftM, cutoffM, main, back⟩ := answer (fun x => Y (index x)) B place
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
      (fun o q => (le_of_eq (transported _ _ (atOperand o) q.atom).symm).trans (charges (place o) q))
      (fun o => atOperand o ▸ joins (place o))
    refine ⟨cut, M, cutRates, charged, joined, names, liftM, cutoffM, fun t ht => (main t ht).trans (chosen.1 t ht).symm,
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
          ((movedChargedCut_congr S (at_o o) (single (place o)) on l sign j t inPlace inOperand matchAt).trans
            (second on l sign j t ht inOperand matchAt).symm))
  · refine ⟨fun _ => E, fun _ _ => rfl, fun B place at_o single liftB growthB truncB backB agree charges joins => ?_⟩
    have at_x : index (place rule.top) = x := at_o rule.top
    subst x
    let own := ListMember.own B (cut := B.threshold) (fun _ _ h => h) (place rule.top) (growthB (place rule.top))
    obtain ⟨M, read, charged, joined⟩ := ListMember.restrict_atCharges own (S' := R) paid
      (charges (place rule.top))
    have keep : ∀ t ∈ R.transitions, t ∈ ((S.working a).items (index (place rule.top))).transitions :=
      paid.2.2.2.2.2.2.1
    have trunc := chosen (single (place rule.top))
    refine ⟨B.threshold, M, fun d hd => ?_, charged, (joins (place rule.top)).trans_eq joined.symm, B.threshold_expressions, fun i => (read.lift i).trans (liftB _ i), fun i => ?_,
      fun t ht => (read.transition t (keep t ht) ht).trans ((truncB _ t (keep t ht)).trans (trunc.1 t ht (keep t ht)).symm),
      fun l sign j t ht matchAt => (read.background l sign j t (keep t ht) ht matchAt).trans
        ((backB _ l sign j t (keep t ht) matchAt).trans (trunc.2 l sign j t ht (keep t ht) matchAt).symm)⟩
    · obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
      exact same ▸ rates t ht
    · intro d word z here there
      rw [read.cutoff i d word z]
      exact agree rule.top i d word z (read.cutoffDomain i d ▸ here) there

#print axioms occurrence_atCharges

end PreparedListRule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
