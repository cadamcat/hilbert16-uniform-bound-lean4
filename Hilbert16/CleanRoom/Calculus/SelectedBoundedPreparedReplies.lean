import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.PositiveBoundedReplies
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
/-! # Selected angular replies at the retained angles -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The prepared working request fixes the retained angles. Each carried family then has
a single angular reply on its own ordinary tests. The lead is fixed before the working backstep.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–205,494–605`. -/
def SelectedBoundedPreparedRepliesWith (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    {Key : Type} (region : Key → Set (ComplexSpace n)) (fits : Key → PacketRequest m n k b → PacketRequest m n k b → Prop) : Prop :=
  ∀ R : PacketRequest m n k b, OrdinaryRequirementsAtGerm R → GapTransitionsAtBands R →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (lead : ℝ), 0 ≤ lead ∧
    ∀ words : PacketRequest m n k b, KeepsLabels R words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
      ∃ (key : Key) (bound : ℕ) (ceiling : Fin m → ℝ),
        IsOpen (region key) ∧ complexify b ∈ region key ∧ (∀ j, 0 < ceiling j) ∧
        ∀ request : PacketRequest m n k b, words.SameBeforeCeiling request →
          (∀ j ∈ request.retainedJoins, request.maximumJoinEpsilon j ≤ ceiling j) →
          ∃ (demand Q : PacketRequest m n k b) (cut : CleanupTruncations C request),
            let W := (D.plan Q).working
            request.RefinesExceptAngles demand ∧ S.ready demand Q ∧ request.Refines W ∧
            (∀ j ∈ request.retainedJoins, W.maximumJoinEpsilon j = request.maximumJoinEpsilon j) ∧
            W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ fits key Q W ∧
            cut = sourceCleanupCut C request ∧
            RepliesAfterUsing .bounded D S mark Q request cut lead

/-- Each working class supplies a bound for the admission distance of
its actual prepared requests. -/
def SelectedBoundedPreparedRepliesInReservedClasses (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  SelectedBoundedPreparedRepliesWith D S mark
    (fun (key : PacketRequest m n k b × ℝ) => key.1.ordinary.larger)
    (fun key Q W => key.1.SameBeforeCeiling W ∧ D.familyReserve Q ≤ max key.2 0)

/-- Choose the actual working request before choosing the carried family. The auxiliary
preparation demand may have wider angles, and the estimates use the original retained angles. -/
private theorem selectedBoundedPreparedRepliesWith_of_replies {D : PacketData C} {S : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {Key : Type} {region : Key → Set (ComplexSpace n)} {fits : Key → PacketRequest m n k b → PacketRequest m n k b → Prop}
    (replies : PositiveAngularRepliesBounded D S mark)
    (forward : ForwardContinuation D S) (certified : CertifiedBoundedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (prepared : PreparedRetainedReplyInputsWith D S region fits) : SelectedBoundedPreparedRepliesWith D S mark region fits := by
  intro R germ gaps asked
  obtain ⟨J, E, room, lead, opened, contains, lead0, reply⟩ :=
    replies forward certified rebase positive pruned R germ asked
  obtain ⟨J', enough, prepare⟩ := prepared R germ gaps asked J E room opened contains
  refine ⟨J', lead, lead0, fun words keeps uses jets taylor => ?_⟩
  obtain ⟨lower, atBound⟩ := reply words keeps uses (enough.trans jets) (enough.trans taylor)
  obtain ⟨key, bound, openRoom', germRoom', atLower⟩ := prepare words keeps uses jets taylor
  obtain ⟨ceilingReply, positiveReply, answer⟩ := atBound bound
  obtain ⟨ceilingPreparation, positivePreparation, inputs⟩ := atLower lower
  refine ⟨key, bound, fun j => min (ceilingReply j) (ceilingPreparation j),
    openRoom', germRoom', fun j => lt_min (positiveReply j) (positivePreparation j), ?_⟩
  intro request before small
  obtain ⟨cut, angle, gapBudget, η, angle0, gap0, η0, cutEq, terms, serve⟩ :=
    answer request before (fun j hj => (small j hj).trans (min_le_left _ _)) (gaps.before keeps before).joins
  obtain ⟨demand, Q, fitsKey, paid, equal⟩ :=
    inputs request before (fun j hj => (small j hj).trans (min_le_right _ _)) cut angle gapBudget η angle0 gap0 η0 terms
  obtain ⟨refines, ready, working, jetQ, taylorQ, fits, closureQ, side, angles, _, demandsE, growth,
    transitions, domain, eqOn, labels, usesQ⟩ := paid
  have respond :=
    serve demand Q refines ready working jetQ taylorQ fits closureQ side angles demandsE growth
      transitions domain eqOn labels usesQ
  exact ⟨demand, Q, cut, refines, ready, working, equal, jetQ, taylorQ, fitsKey, cutEq, respond⟩

/-- Select bounded replies with a reserve cap from the same prepared
class that supplies the working room and exact retained angles. -/
theorem selectedBoundedPreparedRepliesInReservedClasses_of_replies {D : PacketData C} {S : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (replies : PositiveAngularRepliesBounded D S mark)
    (forward : ForwardContinuation D S) (certified : CertifiedBoundedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (prepared : PreparedRetainedReplyInputsInReservedClasses D S) : SelectedBoundedPreparedRepliesInReservedClasses D S mark :=
  selectedBoundedPreparedRepliesWith_of_replies replies forward certified rebase positive pruned prepared

end Hilbert16.CleanRoom
