import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedInsideAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticUniformNegativeReply
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Bounded cleanup estimates on one response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
  Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The cleanup and inside estimates on a marked response with the
ordinary room and finite demands specified.
Source: `03-separation.tex:91–147` and `04-calculus.tex:494–605`. -/
abbrev BoundedCleanupEstimatesAtOn (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (items : PacketRequest m n k b)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) (cap : Fin m → ℝ)
    (J : ℕ) (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (lead lower angle : ℝ) : Prop :=
  ∀ words : PacketRequest m n k b, KeepsLabels items words → words.derivatives ⊆ asked →
    J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∀ c : CoreConfiguration D S room words, c.Marked mark → c.Grown → c.Asked →
      TerminalStripMode.familyWithin .bounded c.A → c.Demands E →
      lower ≤ (D.plan c.Q).working.minimumSideWeight →
      (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ cap j) →
      (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ angle) →
      NegativeChildrenSmallAfter (D.plan c.Q) c.request'
          (fun t => t ∈ c.request'.transitions ∨ t.budget ≤ 1) c.O lead ∧
        (ZeroPrefixGapsOn c.request' c.O (fun i z => lead ≤ familyLead c.A i z) →
          ZeroPrefixJetBoundsInside c.request' c.O lead ∧
          ZeroPrefixJetLimitsInside c.request' c.O (some lead) ∧
          ZeroPrefixFreeDecayInside c.request' c.O (some lead))

/-- One room and one set of finite demands serve cleanup and the inside
estimates for the given word demand and contour ceiling. -/
abbrev BoundedCleanupEstimatesAt (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (items : PacketRequest m n k b)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) (cap : Fin m → ℝ) : Prop :=
  ∃ (J : ℕ) (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (lead lower angle : ℝ),
    IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧ 0 < angle ∧
    BoundedCleanupEstimatesAtOn D S mark items asked cap J E room lead lower angle

/-- Read cleanup and the inside estimates at their common ceiling and
at the lead of the inside estimates. -/
theorem boundedCleanupEstimatesAt_of_parts (items : PacketRequest m n k b)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) (negativeAngle : ℝ) (negativePositive : 0 < negativeAngle)
    (insideCap : Fin m → ℝ) (negative : NegativeCoreAskedAfterAtAngle D S mark items negativeAngle)
    (inside : ∀ minimum, BoundedInsideEstimatesAt D S mark asked insideCap minimum) :
    BoundedCleanupEstimatesAt D S mark items asked (fun j => min negativeAngle (insideCap j)) := by
  obtain ⟨JN, EN, roomN, leadN, lowerN, openN, centreN, _, readN⟩ := negative asked
  obtain ⟨JI, EI, roomI, lead, lowerI, angleI, openI, centreI, lead0, leadFit, angleI0, readI⟩ := inside leadN
  refine ⟨max JN JI, EN ++ EI, roomN ∩ roomI, lead, max lowerN lowerI, min negativeAngle angleI,
    openN.inter openI, ⟨centreN, centreI⟩, lead0, lt_min negativePositive angleI0, ?_⟩
  intro words same subset jet taylor c marked grown askedC within demands side retained free
  let cI : CoreConfiguration D S roomI words := { c with closed := c.closed.trans inter_subset_right }
  have small := readN words same subset ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
    c.bound c.request' c.before (fun j hj => (retained j hj).trans (min_le_left _ _)) c.joinGaps
    c.demand c.Q c.refines c.ready c.working c.jetBound c.taylorBound (c.closed.trans inter_subset_left)
    ((le_max_left _ _).trans side) (fun j hj => (free j hj).trans (min_le_left _ _)) c.coefficients c.agree
    c.labels (fun e he => demands e (List.mem_append_left _ he)) c.ι c.A c.seed c.covers c.angular c.carried
    within marked c.cap c.rooms c.taylor c.rateGap c.O c.keeps c.accepts c.roomsO c.taylorO c.cuts c.atTargets askedC
  refine ⟨?_, ?_⟩
  · obtain ⟨K, H, K0, common, read⟩ := small
    exact ⟨K, H, K0, common, fun i t ht sel hz word hw z fringe target after =>
      read i t ht sel hz word hw z fringe target (leadFit.trans after)⟩
  · exact readI words subset ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor)
      cI marked grown within (fun e he => demands e (List.mem_append_right _ he))
      ((le_max_right _ _).trans side) (fun j hj => (retained j hj).trans (min_le_right _ _))
      (fun j hj => (free j hj).trans (min_le_right _ _))

#print axioms boundedCleanupEstimatesAt_of_parts

end Hilbert16.CleanRoom.PositiveAnalytic
