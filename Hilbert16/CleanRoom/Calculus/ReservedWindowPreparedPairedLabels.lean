import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedPairedLabelValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredChain
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredRoot
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedMeasured
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
/-! # The prepared first-negative estimate on paired responses -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

set_option maxHeartbeats 4500000 in
/-- The selected joinless answer determines the original room and all
orders before the paired family. Its real trials serve the admission,
and the measured child is read on the exact literal seed.
Source: `03-separation.tex:91–112,1211–1299,1335–1427`;
`04-calculus.tex:40–77,494–537,795–817`. -/
theorem exists_preparedPairedLabelValues
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (orders : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (planEq : (fun R => (P.cuts (first R)).plan (paid R)) = D.plan)
    (supplyEq : HEq (P.windowHistoryStates first paid joins service regime within below).availability D.pathSupply)
    (rateEq : D.uniform_forward_anchors.rateConstant = 2)
    (growthEq : D.uniform_forward_anchors.growthBound = growth)
    (certify : ∀ R (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S ↔
      ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (R₀ : PacketRequest m n k b) (fits : ChainRootFitsAt C R₀ ν) (joinless : R₀.retainedJoins = ∅)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceiling : Fin m → ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceiling j) ∧
      ReservedPairedLabelValues V U jets side ceiling sign p (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c) := by
  let ask := firstLeafRootRequest F R₀ (exponentCoordinates m ν)
  let a := first ask
  let R := P.admission a
  obtain ⟨T, jet, taylor, capped⟩ := below a
  obtain ⟨_, _, lead, lead0, atClass⟩ := window T R jet taylor capped
  obtain ⟨side, served⟩ := atClass R (PacketRequest.SameBeforeCeiling.refl R) (fun _ => le_rfl)
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService service.neighbourhood regime R (within ask) (minimum := 0)
      lead0 served backgrounds
  obtain ⟨pointOrder, Dfix, points⟩ :=
    cofinalWindowSeeds_of_preparedRealPool P first paid joins service regime within below a served lead0 backgrounds
      (within ask) service.neighbourhood (orders ask) planEq supplyEq rateEq
  have reply := preparedWindowChildResponses P first paid joins service regime within below window backgrounds
    planEq supplyEq rateEq growthEq certify
  refine ⟨R.ordinary.smaller, max depthOrder pointOrder, side, fun j => R.maximumJoinEpsilon j / 4,
    R.ordinary.smaller_open, R.ordinary.contains_germ, fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, ?_⟩
  intro W jet taylor weight angles roomFit ι A marks controls admitted carried marked W' B E same lifts domains sides H₀ covers
  let old := V.carrier_carries.mp carried
  have angular : A.InAngularRooms := ⟨controls.angles, admitted.hard.side, admitted.hard.rooms⟩
  obtain ⟨ref⟩ := reference A old ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
    roomFit angular admitted.explicit admitted.floor
  have seed := points ref roomFit weight (fun j => by linarith [angles j]) ((le_max_right _ _).trans jet)
    ((le_max_right _ _).trans taylor) admitted.buffers admitted.explicit marks marked
  have certified (S : ControlledHistoryFamily D (P.working a))
      (held : WindowTrackedFamily V near growth S.family S.evaluation) :
      D.uniform_forward_anchors.certified (P.working a) S :=
    (certify _ _).mpr ⟨a, rfl, held⟩
  exact reply.labelValueDecay_of_certified_root positive ν negative fits (paid ask) ((joins ask).trans joinless)
    p hp c hc A marks B E same lifts H₀ sign domains sides (seed.receding certified sign p) covers

#print axioms exists_preparedPairedLabelValues

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
