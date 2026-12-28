import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedWindowAngularDatum
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The angular datum on the served bounded windows of the recorded member -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

namespace OwnAnswers

variable {P : OwnAnswers V growth} {service : RoomService V near}

/-- The actual selected first plans pay their point lifts in their own ordinary rooms.
Source: `03-separation.tex:91–112,142–172,1211–1299`; `04-calculus.tex:46–77,223–241,695–817`. -/
theorem windowAngularDatumWithReserve_of_windowService (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn service)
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
    (backgroundJets : WindowBackgroundsIn V.chart near V.order) :
    ∃ (D : PacketData C) (S : RoomComplexPathSupply C D), FrameDatum V D ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInReservedClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), (∀ positive, GrowthFixedByWords D S (retainedChain hm C D positive)) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  refine P.windowAngularDatumWithReserve regime within order coherence classes orders bounds agree atMarks main backgrounds positive
    window backgroundJets ?_
  intro R
  let a := P.first R
  let W := P.answers.working a
  obtain ⟨T, jet, taylor, below⟩ := within.2 a
  obtain ⟨_, _, lead, lead0, serve⟩ := window T W jet taylor below
  obtain ⟨side, room⟩ := serve W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)
  exact windowTrackedLiftThrough_of_localFrameService P a regime room lead0 backgroundJets (within.1 R)
    service.neighbourhood (orders R)

/-- Read the working class of the datum served by the window service. -/
theorem windowAngularDatum_of_windowService (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn service)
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
    (backgroundJets : WindowBackgroundsIn V.chart near V.order) :
    ∃ (D : PacketData C) (S : RoomComplexPathSupply C D), FrameDatum V D ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), (∀ positive, GrowthFixedByWords D S (retainedChain hm C D positive)) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  obtain ⟨D, S, frame, forward, prepared, rebase, certified, bounded, core⟩ :=
    windowAngularDatumWithReserve_of_windowService regime within order coherence classes orders bounds agree
      atMarks main backgrounds positive window backgroundJets
  exact ⟨D, S, frame, forward, prepared.toClasses, rebase, certified, bounded, core⟩

end OwnAnswers

variable {Y : Fin v → FrameAtom C} {order : ℕ}

/-- A positive member of a recorded list uses the selected scalar replies and the window service of its frame. -/
theorem FiniteListLaw.preparedWindowAngularDatumWithReserve_of_service (law : FiniteListLaw V near order Y)
    (service : RoomService V near) (one : OneCeilingRooms V near) (regime : PacketRegimeWitness C)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgroundJets : WindowBackgroundsIn V.chart near V.order) (e : Fin v)
    (positive : (Y e).core.tree.array.IsPositive) :
    ∃ (D : PacketData (Y e).core) (S : RoomComplexPathSupply (Y e).core D),
      FrameDatum (V.toMember (Y e) (law.inside e)) D ∧ ZeroPrefixPruned (Y e).core ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInReservedClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), GrowthFixedByWords D S (retainedChain hm (Y e).core D positive) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  obtain ⟨growth, shapes, ⟨answers⟩⟩ := law.answered
  obtain ⟨memberRegime⟩ := (sameFrame_of_atom (Y e)).regime_exists regime
  let U := V.toMember (Y e) (law.inside e)
  let serviceU := service.toMember (Y e) (law.inside e)
  have oneU : OneCeilingRooms U near := one
  have backgrounds (i : Fin m) : TerminalMarksFree ((Y e).core.backgroundAtlas i) := by
    rw [(Y e).backgroundAtlas_frame]
    exact law.background_marks i
  have atMarks : ReadsAtMarks U.carrier U.mark (Y e).core :=
    ReadsAtMarks.toMember (law.reads.2 e) (Y e) (law.inside e)
  obtain ⟨P, inside, below, orders, bounded, agree, classes⟩ :=
    (answers.toMember (Y e) (law.inside e)).ownAnswers_exist_one shapes e rfl
      serviceU.neighbourhood.opened serviceU.neighbourhood.contains serviceU.ceiling serviceU.ceiling_positive
      (serviceU.ceiling_eq oneU)
  have within : P.FirstRoomsIn serviceU := ⟨inside, below⟩
  obtain ⟨D, S, frame, forward, prepared, rebase, certified, boundedLift, core⟩ :=
    P.windowAngularDatumWithReserve_of_windowService memberRegime within order (law.coherent e P.plan) classes orders bounded agree
      atMarks (law.marks e) backgrounds positive window backgroundJets
  exact ⟨D, S, frame, law.zero_pruned e, forward, prepared, rebase, certified, boundedLift,
    fun hm growth minimum => core hm (fun _ => growth) minimum⟩

/-- Read the working class of the selected list member. -/
theorem FiniteListLaw.preparedWindowAngularDatum_of_service (law : FiniteListLaw V near order Y)
    (service : RoomService V near) (one : OneCeilingRooms V near) (regime : PacketRegimeWitness C)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgroundJets : WindowBackgroundsIn V.chart near V.order) (e : Fin v)
    (positive : (Y e).core.tree.array.IsPositive) :
    ∃ (D : PacketData (Y e).core) (S : RoomComplexPathSupply (Y e).core D),
      FrameDatum (V.toMember (Y e) (law.inside e)) D ∧ ZeroPrefixPruned (Y e).core ∧
      ForwardContinuation D S ∧ PreparedRetainedReplyInputsInClasses D S ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), GrowthFixedByWords D S (retainedChain hm (Y e).core D positive) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  obtain ⟨D, S, frame, pruned, forward, prepared, rebase, certified, bounded, core⟩ :=
    law.preparedWindowAngularDatumWithReserve_of_service service one regime window backgroundJets e positive
  exact ⟨D, S, frame, pruned, forward, prepared.toClasses, rebase, certified, bounded, core⟩

#print axioms OwnAnswers.windowAngularDatum_of_windowService
#print axioms FiniteListLaw.preparedWindowAngularDatum_of_service
#print axioms OwnAnswers.windowAngularDatumWithReserve_of_windowService
#print axioms FiniteListLaw.preparedWindowAngularDatumWithReserve_of_service

end Hilbert16.CleanRoom.JointGrowth
