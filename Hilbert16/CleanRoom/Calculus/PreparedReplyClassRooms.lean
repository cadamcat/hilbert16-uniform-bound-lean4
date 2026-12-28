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
import Hilbert16.CleanRoom.Calculus.AngularClassRooms
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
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
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # A room of the prepared replies in each class

The requested words and orders fix a prepared room. As the angles of the
class vary, the prepared working box continues to contain that room.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,417–429,494–537`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- Each fixed class of words and orders prepares the inputs of its replies
in a common smaller room, before the side bound and angles are installed. -/
def PreparedReplyInputsByClass (D : PacketData C) (S : RoomComplexPathSupply C D) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∀ (J : ℕ)
      (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)),
    IsOpen room → complexify b ∈ room → ∃ J' : ℕ, J ≤ J' ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J' ≤ words.jetOrder → J' ≤ words.taylorOrder →
    ∃ (room' : Set (ComplexSpace n)) (bound : ℕ), IsOpen room' ∧ complexify b ∈ room' ∧ ∀ lower : ℝ,
      ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∀ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ), 0 < angle → 0 < gapBudget → 0 < η →
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
          ∃ demand Q : PacketRequest m n k b, room' ⊆ (D.plan Q).working.ordinary.larger ∧
            ReplyInputsAt D S request' cut E room bound lower angle gapBudget η demand Q

/-- Forgetting the ordinary room retains the same prepared inputs. -/
theorem PreparedReplyInputsByClass.below (prepared : PreparedReplyInputsByClass D S) :
    PreparedReplyInputsBelow D S := by
  intro request germ gaps asked J E room opened contains
  obtain ⟨J', le, h⟩ := prepared request germ gaps asked J E room opened contains
  refine ⟨J', le, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨_, bound, _, _, atLower⟩ := h words keeps inside jet taylor
  refine ⟨bound, fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := atLower lower
  refine ⟨ceiling, positive, fun R before small cut angle gap η hangle hgap heta terms => ?_⟩
  obtain ⟨demand, Q, _, paid⟩ := inputs R before small cut angle gap η hangle hgap heta terms
  exact ⟨demand, Q, paid⟩

/-- Positive replies with an ordinary room for each class yield the angular
room estimates for every bound of orders. -/
theorem targetAngularRoomsUpTo_of_class_replies (replies : PositiveAngularReplies D S mark)
    (forward : ForwardContinuation D S) (certified : CertifiedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (prepared : PreparedReplyInputsByClass D S) : TargetAngularRoomsUpTo C D S mark := by
  apply TargetAngularRoomsAskedByClass.upTo
  intro request germ gaps asked
  obtain ⟨J, E, room, roomOpen, roomAt, reply⟩ := replies forward certified rebase positive pruned request germ asked
  obtain ⟨J', hJ, prepare⟩ := prepared request germ gaps asked J E room roomOpen roomAt
  refine ⟨J', fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lower, atBound⟩ := reply words keeps inside (hJ.trans jet) (hJ.trans taylor)
  obtain ⟨room', bound, room'Open, room'At, atLower⟩ := prepare words keeps inside jet taylor
  obtain ⟨ceilingP, positiveP, inputs⟩ := atLower lower
  obtain ⟨ceilingR, positiveR, answer⟩ := atBound bound
  refine ⟨room', bound, fun j => min (ceilingR j) (ceilingP j), room'Open, room'At,
    fun j => lt_min (positiveR j) (positiveP j), fun request' before below => ?_⟩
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
  obtain ⟨leads, _, answers⟩ := perControls controls
  exact ⟨leads, answers⟩

#print axioms PreparedReplyInputsByClass
#print axioms PreparedReplyInputsByClass.below
#print axioms targetAngularRoomsUpTo_of_class_replies

end Hilbert16.CleanRoom
