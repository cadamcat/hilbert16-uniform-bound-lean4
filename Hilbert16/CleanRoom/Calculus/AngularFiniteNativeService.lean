import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteMarkedOccurrence
import Hilbert16.CleanRoom.Calculus.AngularFinitePreparedFrames
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowListScalar
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The finite word frames on the marked chart

The derivative packets use the literal selected list on the same real
chart. The separation data are formed from their own fitted working
answers, and the final values use agreement at the marked inputs.
Source: 03-separation.tex:91–112,1236–1299,1335–1427;
04-calculus.tex:42–77,223–241,356–402,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D} {near : Set (ComplexSpace n)}

set_option maxHeartbeats 6500000 in
/-- A selected list occurrence with a bounded window service supplies
its own compiled separation datum on the same marked chart. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.SelectedPreparedMember.exists_cutoffWordFrame
    (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain)
    (regime : PacketRegimeWitness C) (order : ℕ)
    (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan)
    (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    Nonempty (FittedNegativeWordFrame C V) := by
  rcases M with ⟨size, atoms, e, rfl, growth, shape, answers⟩
  let atom := atoms e
  let lift (x : Space (n + k)) (_ : x ∈ atom.core.realDomain) :
      atom.core.realLift x = K.realLift x := congrFun atom.realLift_frame x
  let chart := Series.ServedChart.ofFrame V atom.background_frame atom.logarithm_frame inside lift
  let service' : RoomService chart near :=
    Series.ServedChart.ofFrame_service V atom.background_frame atom.logarithm_frame inside lift service
  let original := (answers.scalar shape (X := V.carrier) rfl e).below (service.ceiling 0)
  obtain ⟨first, paid, joins, within, ten, below⟩ := answers.exists_windowScalar_onAnswer shape e service
  let scalar := original.withCarrier chart.carrier rfl rfl rfl
  let P := PreparedWindowWordFrame.ofScalarAnswers scalar (shape e) first paid joins service' regime within below
    window backgrounds ten order (coherent _)
  have cutoffs (a : P.answers.Answer) (angles : Fin m → ℝ) :
      P.answers.PreciseAtWithCutoffs a angles 0 0 :=
    original.withCarrier_cutoffs chart.carrier rfl rfl rfl (answers.scalar_cutoffs shape e a.val angles)
  exact ⟨⟨growth e, P, cutoffs, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 6500000 in
/-- The selected occurrence supplies every required derivative word on
the fixed service on the marked chart. -/
theorem PreparedListedDatumOn.exists_cutoffWordFrames_of_service (hm : 0 < m)
    (listed : PreparedListedDatumOn V D) (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    ∀ w : List (ComplexDerivativeSlot (n + k)),
      Nonempty (FittedNegativeWordFrame (retainedWordPacket hm C D w).1 V) := by
  obtain ⟨M, _, _, _, _, _, _, inside, coherence, _⟩ := listed.exists_finiteOccurrence
  have coreInside : C.realDomain ⊆ K.realDomain := M.core ▸ inside M.selected
  have transport {X Y : PacketCore Tag F n b} (same : X = Y) (order : ℕ)
      (read : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest X R, PacketCoherence X order plan) :
      ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Y R, PacketCoherence Y order plan := by
    subst Y
    exact read
  have coreCoherent (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) :
      PacketCoherence C D.coherenceOrder plan := by
    exact transport M.core D.coherenceOrder (coherence M.selected) plan
  intro w
  let word := retainedPreparedMember hm D M w
  let exactWord := retainedWordPacket hm C D w
  have wordInside : exactWord.1.realDomain ⊆ K.realDomain :=
    (retainedWordRestriction hm C D w).real_subset.trans coreInside
  have wordCoherent (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest exactWord.1 R) :
      PacketCoherence exactWord.1 D.coherenceOrder plan := by
    cases w with
    | nil => exact coreCoherent plan
    | cons slot w =>
      let prior := retainedWordPacket hm C D w
      exact coherence_of_injective_lift _ (retainedKept hm prior.1 prior.2 slot).primitiveLift_injective plan
  exact word.exists_cutoffWordFrame wordInside exactWord.2.regime D.coherenceOrder wordCoherent service window backgrounds

set_option maxHeartbeats 6500000 in
/-- The selected occurrence supplies every required derivative word on
the fixed service, and the seed uses its own fitted chart carriage. -/
theorem PreparedListedDatumOn.fittedWordFrames_of_service (hm : 0 < m)
    (listed : PreparedListedDatumOn V D) (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (carried : ∀ {room words} (c : CoreConfiguration D S room words),
      (D.plan c.Q).working.ordinary.larger ⊆ near → c.Marked V.mark →
      TerminalStripMode.familyWithin .bounded c.A → ResponseSourceLosses c.O → V.carrier.Carries c.A) :
    PreparedFiniteFittedWordFrames V hm D S := by
  intro positive N
  exact ⟨near, service.neighbourhood.opened, service.neighbourhood.contains, carried, fun w =>
    listed.exists_cutoffWordFrames_of_service hm service window backgrounds w.val⟩

#print axioms SelectedPreparedMember.exists_cutoffWordFrame
#print axioms PreparedListedDatumOn.exists_cutoffWordFrames_of_service
#print axioms PreparedListedDatumOn.fittedWordFrames_of_service

end Hilbert16.CleanRoom.Route
