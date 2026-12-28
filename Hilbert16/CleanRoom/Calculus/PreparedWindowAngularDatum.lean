import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ForwardAnswersRead
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveMemberDatum
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveZeroGerms
import Hilbert16.CleanRoom.Calculus.PreparedReplyClassRooms
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedWindowCertify
import Hilbert16.CleanRoom.Calculus.PreparedWindowDatum
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowInside
import Hilbert16.CleanRoom.Calculus.PreparedWindowRebase
import Hilbert16.CleanRoom.Calculus.PreparedWindowStarts
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexSupplyAssembly
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameLifts
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftFirst
import Hilbert16.CleanRoom.Tools.JointLawUniformLeftSlack
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The prepared angular reading of a bounded scalar datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near}

set_option maxHeartbeats 6000000 in
/-- The selected scalar answers supply one datum for the exact bounded
point lift, the canonical angular preparation and the prepared terminal
reads of all its required derivative words.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1427`;
`04-calculus.tex:46–77,223–241,494–605,695–817`. -/
theorem windowAngularDatumWithReserve (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn service)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (classes : P.ClassOrders service.ceiling)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder)
    (bounds : ∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
      (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound)
    (agree : ∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
      W₀.SameBeforeCeiling (P.answers.working (P.first R')))
    (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) (positive : C.tree.array.IsPositive)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgroundJets : WindowBackgroundsIn V.chart near V.order)
    (lifts : ∀ R, WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R)) :
    ∃ (D : PacketData C) (S : RoomComplexPathSupply C D), FrameDatum V D ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInReservedClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), (∀ positive, GrowthFixedByWords D S (retainedChain hm C D positive)) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  let old := P.trackedHistories service regime within
  have laterOld : old.LaterFamilies := trackedHistories_later
  have targets : old.TargetFamilies := trackedHistories_targets
  have probesOld : old.ProbesAndAims := trackedHistories_probesAndAims
  let H := P.windowTrackedHistories service regime within
  have later : H.LaterFamilies := windowHistories_later window backgroundJets
  have probes : H.ProbesAndAims := windowHistories_probesAndAims
  let D := H.datum regime later targets probes order coherence
  have controlled := frame_controlledReplies service regime within laterOld targets probesOld order coherence
    classes orders atMarks main backgrounds (uniformLeftSlack F b)
  have answers := frame_forwardReplies service regime within laterOld targets probesOld order coherence
    classes orders atMarks main backgrounds (uniformLeftSlack F b)
  obtain ⟨oldPath, marked, prepare, forward⟩ := frame_retainedWorkingClassContinuation service regime within laterOld targets
    probesOld order coherence classes orders atMarks main backgrounds controlled answers
  obtain ⟨S, markedS, prepared, replies⟩ := windowHistories_retainedContinuation
    (fits := fun (key : PacketRequest m n k b) working => key.SameBeforeCeiling working)
    later targets probes order coherence
    laterOld probesOld oldPath marked (prepare (zeroGermsAgree_of_positive D positive)) forward
  have continues : ContinuesAtMarks V D := ⟨windowHistories_starts later targets probes,
    S, markedS, fun _ => (PreparedRetainedReplyInputsInClasses.toRoom prepared).toByClass.below, replies⟩
  have frame := H.frameDatum regime later targets probes order coherence continues trackedHistories_carriedTargets bounds agree
  have capped : PreparedRetainedReplyInputsInReservedClasses D S :=
    PreparedRetainedReplyInputsInClasses.withReserveBound prepared 0 (fun Q => by
      change (0 : ℝ) ≤ max 0 0
      exact le_max_right _ _)
  exact ⟨D, S, frame, replies.continuation, capped, later,
    certifiedThrough_windowHistories_slow later targets probes order coherence
      (trackedLiftThrough_first P service regime within orders),
    certifiedBoundedThrough_of_localLifts within later targets probes order coherence lifts,
    fun hm symbols minimum => insideCoreMark_of_windowHistoriesWith (minimum := minimum) later targets probes order coherence window backgroundJets lifts hm S symbols⟩

/-- Read the angular datum with its working preparation class. -/
theorem windowAngularDatumWith (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn service)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (classes : P.ClassOrders service.ceiling)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder)
    (bounds : ∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
      (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound)
    (agree : ∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
      W₀.SameBeforeCeiling (P.answers.working (P.first R')))
    (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) (positive : C.tree.array.IsPositive)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgroundJets : WindowBackgroundsIn V.chart near V.order)
    (lifts : ∀ R, WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R)) :
    ∃ (D : PacketData C) (S : RoomComplexPathSupply C D), FrameDatum V D ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), (∀ positive, GrowthFixedByWords D S (retainedChain hm C D positive)) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  obtain ⟨D, S, frame, forward, prepared, rebase, certified, bounded, core⟩ :=
    windowAngularDatumWithReserve regime within order coherence classes orders bounds agree
      atMarks main backgrounds positive window backgroundJets lifts
  exact ⟨D, S, frame, forward, prepared.toClasses, rebase, certified, bounded, core⟩

theorem windowAngularDatum (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn service)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (classes : P.ClassOrders service.ceiling)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder)
    (bounds : ∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
      (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound)
    (agree : ∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
      W₀.SameBeforeCeiling (P.answers.working (P.first R')))
    (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) (positive : C.tree.array.IsPositive)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      WindowServesRoomsWith V.chart V.mark V.order V.power near service.depth (service.jets T) Q)
    (backgroundJets : WindowBackgroundsIn V.chart near V.order)
    (lifts : ∀ R, WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R)) :
    ∃ (D : PacketData C) (S : RoomComplexPathSupply C D), FrameDatum V D ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), (∀ positive, GrowthFixedByWords D S (retainedChain hm C D positive)) →
        InsideCoreMarkUsing .bounded D S V.mark := by
  obtain ⟨D, S, frame, forward, prepared, rebase, certified, bounded, core⟩ :=
    windowAngularDatumWithReserve regime within order coherence classes orders bounds agree atMarks main backgrounds positive
      (fun T Q jet taylor below => ⟨service.depth, service.jets T, window T Q jet taylor below⟩) backgroundJets lifts
  exact ⟨D, S, frame, forward, prepared.toClasses, rebase, certified, bounded, fun hm symbols => core hm symbols none⟩

#print axioms windowAngularDatumWith
#print axioms windowAngularDatumWithReserve

#print axioms windowAngularDatum

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
