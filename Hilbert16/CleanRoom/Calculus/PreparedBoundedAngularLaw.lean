import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularFromReplies
import Hilbert16.CleanRoom.Calculus.PositiveBoundedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveBoundedReplies
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveWithinAssembly
import Hilbert16.CleanRoom.Calculus.PreparedBoundedInside
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Angular datum laws from prepared bounded ordinary windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- A fixed accuracy lead is an allowed choice at every accuracy. -/
private theorem boundsAfter_of_fixed {asked : PacketRequest m n k b} {lead : ℝ}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
    (bounds : TargetAngularPacketBoundsAfter asked lead O (some lead)) :
    TargetAngularPacketBoundsAfter asked lead O := by
  obtain ⟨M, p, far, L, M0, p0, L0, leadLe, common, targets, domain, next, jet, limit, decay, gap⟩ := bounds
  refine ⟨M, p, far, L, M0, p0, L0, leadLe, common, targets, domain, next, jet, ?_, ?_, gap⟩
  · intro word hw ordinary η η0
    obtain ⟨H, _, lead0, farH, read⟩ := limit word hw ordinary η η0
    exact ⟨H, lead, lead0, farH, read⟩
  · intro word hw l first weight η η0
    obtain ⟨H, _, lead0, farH, read⟩ := decay word hw l first weight η η0
    exact ⟨H, lead, lead0, farH, read⟩

/-- The usual carried tests are among the tests admitted by the bounded
ordinary window comparison. -/
theorem PositiveAngularRepliesBounded.replies
    (after : PositiveAngularRepliesBounded D continuation mark)
    (through : CertifiedBoundedThrough D mark) : PositiveAngularReplies D continuation mark := by
  apply positiveAngularReplies_of_afterAt
  intro forward _ rebase positive pruned request germ asked
  obtain ⟨J, E, room, lead, opened, centre, lead0, byWords⟩ :=
    after forward through rebase positive pruned request germ asked
  refine ⟨J, E, room, opened, centre, fun words keeps used jet taylor => ?_⟩
  obtain ⟨lower, byBound⟩ := byWords words keeps used jet taylor
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, ceiling0, later⟩ := byBound bound
  refine ⟨ceiling, ceiling0, fun request' before retained gaps => ?_⟩
  obtain ⟨cut, angle, budget, eta, angle0, budget0, eta0, _, terms, serve⟩ := later request' before retained gaps
  refine ⟨cut, angle, budget, eta, angle0, budget0, eta0, terms, fun demand Q => ?_⟩
  intro W refines ready working jetBound taylorBound fit closed side angles demands growthUses gapClause
    coefficients agreement labels nextUses
  have replies := serve demand Q refines ready working jetBound taylorBound fit closed side
    angles demands growthUses gapClause coefficients agreement labels nextUses
  refine ⟨lead, lead0, fun ι A seed covers angular carries within marked cap room taylor rates => ?_⟩
  obtain ⟨K, hK⟩ := within
  obtain ⟨O, joins, sides, taylorO, ordinary, anchors, cuts, losses, bounds, cleanup⟩ :=
    replies ι A seed covers angular carries ⟨K, hK.hard, hK.explicit, hK.floor, hK.buffers, hK.jets⟩
      marked cap room taylor rates
  exact ⟨O, joins, sides, taylorO, ordinary, anchors, cuts, losses, boundsAfter_of_fixed bounds, cleanup⟩

/-- At the selected datum, the estimates on a bounded ordinary window
therefore give the angular law on the admitted tests of the datum. -/
theorem angularDatumLaw_of_preparedBounded {V : ServedChart C}
    (datum : FrameDatum V D) (pruned : ZeroPrefixPruned C)
    (forward : ForwardContinuation D continuation) (prepared : PreparedReplyInputsBelow D continuation)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedThrough D V.mark) (bounded : CertifiedBoundedThrough D V.mark)
    (positive : C.tree.array.IsPositive)
    (inside : InsideCoreMarkUsing .bounded D continuation V.mark)
    (negative : NegativeRateBelowLast D continuation) : AngularDatumLaw C := by
  obtain ⟨_, starts, rebases, labelGrowth, full⟩ := datum.receipts
  have replies := PositiveAngularRepliesBounded.replies
    (positiveAngularReplies_of_boundedPartsMark forward (negativeCoreAsked_of_rate negative) inside) bounded
  have asked := targetAngularEstimatesAsked_of_replies replies forward certified rebase positive pruned prepared
  exact ⟨D, continuation, V.mark, (AngularDatumLawWithRefined.of_asked starts rebases labelGrowth full asked).law⟩

/-- At the prepared retained angles the selected bounded estimates keep
both the canonical cleanup cut and the common lead. -/
theorem selectedBoundedPreparedReplies_of_prepared
    (forward : ForwardContinuation D continuation) (prepared : PreparedRetainedReplyInputsByClass D continuation)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedBoundedThrough D mark) (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (inside : InsideCoreMarkUsing .bounded D continuation mark) (negative : NegativeRateBelowLast D continuation) :
    SelectedBoundedPreparedReplies D continuation mark :=
  selectedBoundedPreparedReplies_of_replies
    (positiveAngularReplies_of_boundedPartsMark forward (negativeCoreAsked_of_rate negative) inside)
    forward certified rebase positive pruned prepared

/-- The selected bounded replies preserve a representative of the working
request class for later choices of backstep, side weight and angles. -/
theorem selectedBoundedPreparedRepliesInClasses_of_prepared
    (forward : ForwardContinuation D continuation) (prepared : PreparedRetainedReplyInputsInClasses D continuation)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedBoundedThrough D mark) (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (inside : InsideCoreMarkUsing .bounded D continuation mark) (negative : NegativeRateBelowLast D continuation) :
    SelectedBoundedPreparedRepliesInClasses D continuation mark :=
  selectedBoundedPreparedRepliesInClasses_of_replies
    (positiveAngularReplies_of_boundedPartsMark forward (negativeCoreAsked_of_rate negative) inside)
    forward certified rebase positive pruned prepared

/-- The selected datum gives the angular law when cleanup and the inside
estimates are read at the same lead from the working cut. -/
theorem angularDatumLaw_of_preparedBoundedAfter {V : ServedChart C}
    (datum : FrameDatum V D) (pruned : ZeroPrefixPruned C)
    (forward : ForwardContinuation D continuation) (prepared : PreparedReplyInputsBelow D continuation)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedThrough D V.mark) (bounded : CertifiedBoundedThrough D V.mark)
    (positive : C.tree.array.IsPositive)
    (inside : ∀ L, InsideCoreMarkWith .bounded (some L) D continuation V.mark)
    (negative : NegativeRateBelowLastAfter D continuation V.mark) : AngularDatumLaw C := by
  obtain ⟨_, starts, rebases, labelGrowth, full⟩ := datum.receipts
  have replies := PositiveAngularRepliesBounded.replies
    (positiveAngularRepliesBounded_of_partsAfter forward (negativeCoreAskedAfter_of_rate negative) inside) bounded
  have asked := targetAngularEstimatesAsked_of_replies replies forward certified rebase positive pruned prepared
  exact ⟨D, continuation, V.mark, (AngularDatumLawWithRefined.of_asked starts rebases labelGrowth full asked).law⟩

/-- The prepared working class and canonical cleanup cut are retained when
both angular estimates use the same lead. -/
theorem selectedBoundedPreparedRepliesInClasses_of_preparedAfter
    (forward : ForwardContinuation D continuation) (prepared : PreparedRetainedReplyInputsInClasses D continuation)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedBoundedThrough D mark) (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (inside : ∀ L, InsideCoreMarkWith .bounded (some L) D continuation mark)
    (negative : NegativeRateBelowLastAfter D continuation mark) :
    SelectedBoundedPreparedRepliesInClasses D continuation mark :=
  selectedBoundedPreparedRepliesInClasses_of_replies
    (positiveAngularRepliesBounded_of_partsAfter forward (negativeCoreAskedAfter_of_rate negative) inside)
    forward certified rebase positive pruned prepared

#print axioms angularDatumLaw_of_preparedBoundedAfter
#print axioms selectedBoundedPreparedRepliesInClasses_of_preparedAfter
#print axioms selectedBoundedPreparedRepliesInClasses_of_prepared
#print axioms PositiveAngularRepliesBounded.replies
#print axioms angularDatumLaw_of_preparedBounded
#print axioms selectedBoundedPreparedReplies_of_prepared

end Hilbert16.CleanRoom

