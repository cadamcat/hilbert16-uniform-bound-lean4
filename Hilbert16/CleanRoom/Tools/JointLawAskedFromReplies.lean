import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # The angular estimates which a request asks, from the replies of a datum

The replies of a datum and its continuation (`PositiveAngularReplies`) read carried families whose seeds have as lifts
the marks of the free logarithms of their members, and so do the estimates which a request asks
(`TargetAngularEstimatesAsked`, `TargetAngularRoomsAsked`). They follow from the replies when the datum prepares,
for every later request below a ceiling and for the cuts, angles, gap budget and part of the side weight which the replies
choose with it, a ready input whose working request has the inputs which the replies read (`PreparedReplyInputsBelow`;
with one room in the larger boxes, `PreparedReplyInputs`).
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,80–90,128–134,197–205,223–231,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The inputs of the replies at one ready input: the demand refines the later request apart from the angles, the
working request of the ready input refines the later request with orders at most the bound, fits the cuts, has its
larger box in the room and the side weight at least the lower bound, the other angles at most the given angle and at
least a quarter of each retained angle, asks the finite demands of each member of `E`, and asks the labels, uses, words and transitions of a request for the kept children and the asked words whose growth is
below the part `η` of the side weight, a gap transition at every band below the gap budget or of the later
request, the coefficients on the closure of its larger box, the zero labels and the fringe uses.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/
def ReplyInputsAt {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (request' : PacketRequest m n k b) (cut : CleanupTruncations C request')
    (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (bound : ℕ) (lower angle gapBudget η : ℝ) (demand Q : PacketRequest m n k b) : Prop :=
  let W := (D.plan Q).working
  request'.RefinesExceptAngles demand ∧ continuation.ready demand Q ∧
  request'.Refines W ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
  CleanupTermsFit cut W ∧ closure W.ordinary.larger ⊆ room ∧
  lower ≤ W.minimumSideWeight ∧
  (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) ∧
  (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j / 4 ≤ W.maximumJoinEpsilon j) ∧
  (∀ e ∈ E, JointGrowth.DemandsIn e W) ∧
  (∃ L : PacketRequest m n k b, L.labels ⊆ W.labels ∧ (∀ u ∈ L.domainUses, u ∈ W.domainUses) ∧
    L.derivatives ⊆ W.derivatives ∧ (∀ t ∈ L.transitions, t ∈ W.transitions) ∧
    (∀ t ht hzero a, a ∈ (cut t ht hzero).terms → 0 ≤ a →
      (PacketLabel.child t.band t.prefixValues a).1 ≠ Fin.last m →
      ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
        owner := t.band, region := .fringe} : PacketDomainUse m) ∈ L.domainUses) ∧
    (∀ t (ht : t ∈ W.transitions), t ∉ request'.transitions → ∀ a ∈ ((D.plan Q).truncation t ht).terms,
      0 ≤ a → (PacketLabel.child t.band t.prefixValues a).1 ≠ Fin.last m →
      ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
        owner := t.band, region := .fringe} : PacketDomainUse m) ∈ L.domainUses) ∧
    request'.derivatives ⊆ L.derivatives ∧
    2 * (D.uniform_forward_anchors.growthBound L + 1) ≤ η * W.minimumSideWeight) ∧
  (∀ sign (j : Fin m), ∃ t ∈ W.transitions, t.sign = sign ∧ t.band = j ∧
    t.prefixValues = 0 ∧ 0 < t.budget ∧ (t.budget ≤ gapBudget ∨ t ∈ request'.transitions)) ∧
  (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
  EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) ∧
  (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) ∧
  (∀ sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses)

/-- The datum prepares the inputs of its replies: for every request asking the gaps at every band and every finite set of
derivative words, every order, every finite list `E` of requests and every open room about the ordinary point, a larger order and a
smaller open room about it are fixed; for the words and orders of each request which keeps its labels, asks only these words and has its orders
at least this order, a bound of the orders and, for every lower bound of the side weight, a ceiling of the retained angles;
for every request which agrees with it before the ceiling and has its retained angles below the ceiling, and for every
cut, angle, gap budget and part of the side weight, a demand and a ready input with the inputs of the replies
(`ReplyInputsAt`) whose larger box contains the smaller room.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,128–134,197–205,223–231,417–429,494–605`. -/
def PreparedReplyInputs {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D) :
    Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∀ (J : ℕ)
      (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)),
    IsOpen room → complexify b ∈ room → ∃ (J' : ℕ) (room' : Set (ComplexSpace n)),
    J ≤ J' ∧ IsOpen room' ∧ complexify b ∈ room' ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J' ≤ words.jetOrder → J' ≤ words.taylorOrder → ∃ bound : ℕ, ∀ lower : ℝ,
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∀ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ), 0 < angle → 0 < gapBudget → 0 < η →
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
          ∃ demand Q : PacketRequest m n k b, room' ⊆ (D.plan Q).working.ordinary.larger ∧
            ReplyInputsAt D continuation request' cut E room bound lower angle gapBudget η demand Q

/-- The datum prepares the inputs of its replies below a ceiling, without one room: `PreparedReplyInputs` without the
smaller room in the larger boxes.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,128–134,197–205,223–231,417–429,494–605`. -/
def PreparedReplyInputsBelow {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D) :
    Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∀ (J : ℕ)
      (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)),
    IsOpen room → complexify b ∈ room → ∃ J' : ℕ, J ≤ J' ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J' ≤ words.jetOrder → J' ≤ words.taylorOrder → ∃ bound : ℕ, ∀ lower : ℝ,
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∀ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ), 0 < angle → 0 < gapBudget → 0 < η →
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
          ∃ demand Q : PacketRequest m n k b,
            ReplyInputsAt D continuation request' cut E room bound lower angle gapBudget η demand Q

/-- The replies of a datum whose continuation answers on forward targets, which is certified through points at the mark,
whose scalar is positive with its tree pruned at the zero prefixes and which prepares the inputs of its replies, answer the angular estimates
which a request asks, on carried families with marked seeds, with one room and one ceiling after the words and orders.
The order and the room are those prepared for the order and the room of the replies; the bound is the prepared one; the
ceiling is the smaller of the prepared ceiling at the lower bound of the replies and the ceiling of the replies at the
bound.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,80–90,128–134,197–205,223–231,494–605`. -/
theorem targetAngularRoomsAsked_of_replies {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (replies : PositiveAngularReplies D continuation mark) (forward : ForwardContinuation D continuation)
    (certified : CertifiedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (prepared : PreparedReplyInputs D continuation) : TargetAngularRoomsAsked C D continuation mark := by
  intro request germ gaps asked
  obtain ⟨J, E, room, roomOpen, roomAt, reply⟩ := replies forward certified rebase positive pruned request germ asked
  obtain ⟨J', room', hJ, room'Open, room'At, prepare⟩ := prepared request germ gaps asked J E room roomOpen roomAt
  refine ⟨J', room', room'Open, room'At, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lower, atBound⟩ := reply words keeps inside (hJ.trans jet) (hJ.trans taylor)
  obtain ⟨bound, atLower⟩ := prepare words keeps inside jet taylor
  obtain ⟨ceilingP, positiveP, inputs⟩ := atLower lower
  obtain ⟨ceilingR, positiveR, answer⟩ := atBound bound
  refine ⟨bound, fun j => min (ceilingR j) (ceilingP j), fun j => lt_min (positiveR j) (positiveP j),
    fun request' before below => ?_⟩
  obtain ⟨cut, angle, gapBudget, η, angle0, gap0, η0, terms, serve⟩ :=
    answer request' before (fun j hj => (below j hj).trans (min_le_left _ _)) (gaps.before keeps before).joins
  obtain ⟨demand, Q, hroom', refines, ready, working, jetQ, taylorQ, fits, closureQ, side, angles, quarter, demandsE, growth,
      transitions, domain, eqOn, labels, uses⟩ :=
    inputs request' before (fun j hj => (below j hj).trans (min_le_right _ _)) cut angle gapBudget η angle0 gap0 η0
      terms
  refine ⟨demand, Q, cut, hroom', jetQ, taylorQ, quarter, refines, ready, working, domain, eqOn, fits, labels, uses,
    fun controls => ?_⟩
  obtain ⟨_, perControls⟩ := serve demand Q refines ready working jetQ taylorQ fits closureQ side angles demandsE growth
    transitions domain eqOn labels uses
  obtain ⟨leads, -, answers⟩ := perControls controls
  exact ⟨leads, answers⟩

/-- The replies of a datum whose continuation answers on forward targets, which is certified through points at the mark,
whose scalar is positive with its tree pruned at the zero prefixes and which prepares the inputs of its replies below
a ceiling, answer the
angular estimates which a request asks below one ceiling, on carried families with marked seeds.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,80–90,128–134,197–205,223–231,494–605`. -/
theorem targetAngularEstimatesAsked_of_replies {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (replies : PositiveAngularReplies D continuation mark) (forward : ForwardContinuation D continuation)
    (certified : CertifiedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (prepared : PreparedReplyInputsBelow D continuation) : TargetAngularEstimatesAsked C D continuation mark := by
  intro request germ gaps asked
  obtain ⟨J, E, room, roomOpen, roomAt, reply⟩ := replies forward certified rebase positive pruned request germ asked
  obtain ⟨J', hJ, prepare⟩ := prepared request germ gaps asked J E room roomOpen roomAt
  refine ⟨J', fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lower, atBound⟩ := reply words keeps inside (hJ.trans jet) (hJ.trans taylor)
  obtain ⟨bound, atLower⟩ := prepare words keeps inside jet taylor
  obtain ⟨ceilingP, positiveP, inputs⟩ := atLower lower
  obtain ⟨ceilingR, positiveR, answer⟩ := atBound bound
  refine ⟨bound, fun j => min (ceilingR j) (ceilingP j), fun j => lt_min (positiveR j) (positiveP j),
    fun request' before below => ?_⟩
  obtain ⟨cut, angle, gapBudget, η, angle0, gap0, η0, terms, serve⟩ :=
    answer request' before (fun j hj => (below j hj).trans (min_le_left _ _)) (gaps.before keeps before).joins
  obtain ⟨demand, Q, refines, ready, working, jetQ, taylorQ, fits, closureQ, side, angles, quarter, demandsE, growth,
      transitions, domain, eqOn, labels, uses⟩ :=
    inputs request' before (fun j hj => (below j hj).trans (min_le_right _ _)) cut angle gapBudget η angle0 gap0 η0
      terms
  refine ⟨demand, Q, cut, jetQ, taylorQ, quarter, refines, ready, working, domain, eqOn, fits, labels, uses,
    fun controls => ?_⟩
  obtain ⟨_, perControls⟩ := serve demand Q refines ready working jetQ taylorQ fits closureQ side angles demandsE growth
    transitions domain eqOn labels uses
  obtain ⟨leads, -, answers⟩ := perControls controls
  exact ⟨leads, answers⟩

#print axioms ReplyInputsAt
#print axioms PreparedReplyInputs
#print axioms PreparedReplyInputsBelow
#print axioms targetAngularRoomsAsked_of_replies
#print axioms targetAngularEstimatesAsked_of_replies

end Hilbert16.CleanRoom
