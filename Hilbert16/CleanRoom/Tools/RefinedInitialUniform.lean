import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.CleanRoom.Tools.InitialChartForwardLaw
import Hilbert16.FramePolynomial.Pending.ChartRoomContinuation
/-! # The uniform datum of the refined initial chart -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.LocalElimination Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)

/-- The selected chart continuations and the fitted numerical bounds use
the identical initial datum. Every reached state retains the request-level
label growth of its own fitted request.
Source: `03-separation.tex:91–112,1211–1287`, `04-calculus.tex:46–77,223–241,1107–1113`. -/
def initialChart_pathSupply_of_roomLifts (lifts : InitialChartRoomLifts C hm E) :
    RoomComplexPathSupply _ (initialChartRoomData C hm E) := by
  let D := initialChartRoomData C hm E
  refine {
    rooms := chartSupplyRooms D E (fun _ _ _ => Iff.rfl)
    evaluations := DatumEvaluationRooms.unrestricted _ D
    ready := initialChartRetainedInputReady D
    ready_exists := initialChartRetainedInputReady_exists D
    ready_enlarge := initialChartRetainedInputReady_enlarge D
    refines := fun R Q h => (complexSupplyReady_spec D R Q h.1).1
    retained_joins := fun R Q h => (complexSupplyReady_spec D R Q h.1).2.1
    buffer_requests := fun R Q h => (complexSupplyReady_spec D R Q h.1).2.2.1
    safe_interval := fun R Q h => (complexSupplyReady_spec D R Q h.1).2.2.2.1
    collar_window := fun R Q h => (complexSupplyReady_spec D R Q h.1).2.2.2.2.1
    order := fun R Q h => (complexSupplyReady_spec D R Q h.1).2.2.2.2.2
    planned := fun _ _ h => h.2.1
    controlled_response := fun _ Q _ ι A Ev covers rooms taylor =>
      ⟨D.planned_response Q ι A covers rooms.1 Ev, trivial, rooms, ⟨taylor⟩,
        fun _ => rfl, fun _ => le_rfl,
        PacketData.planned_response_cuts D Q ι A covers rooms.1 Ev,
        fun L hL => D.planned_growth Q ι A covers rooms.1 Ev L hL,
        (D.planned_response Q ι A covers rooms.1 Ev).keepsJoins_of_family_eq rfl⟩
    lifts := ?_ }
  intro R Q ready ι A Ev _ _ rooms taylor atoms order μ
  obtain ⟨K,H,supported,selected⟩ := lifts R Q ready ι A Ev rooms taylor atoms order μ
  refine ⟨K,H,supported,fun points past small late domains sample _occurrences nonreal angular inside => ?_⟩
  obtain ⟨lifted,request,nextRooms,_,incident,states,zero,affine⟩ :=
    selected points past small late domains sample nonreal angular inside
  have growth : AvailabilityLabelGrowth lifted.supply D.uniform_forward_anchors.growthBound := by
    intro h L fits
    obtain ⟨U,eq⟩ := states h
    exact fittedState_growth C hm E C.free_open subset_rfl (lifted.supply.state h) U eq L fits
  exact ⟨lifted,request,nextRooms,trivial,⟨growth,incident⟩,zero,affine⟩

/-- Uniform law on the selected refined initial datum. -/
theorem initialChart_uniformOn_of_roomLifts (lifts : InitialChartRoomLifts C hm E) :
    UniformDatumOn (initialChartRoomData C hm E) :=
  ⟨⟨initialChart_pathSupply_of_roomLifts C hm E lifts⟩,
    initialChartRoomData_startRestrictions C hm E,
    initialChartRoomData_rebaseDomains C hm E,
    fittedAvailability_growth C hm E C.free_open subset_rfl,
    initialChartRoomData_fullForward C hm E (initialChartRateBounds C hm E)⟩

/-- The refined initial core with all complex test laws. -/
theorem initialChart_uniform_of_roomLifts (lifts : InitialChartRoomLifts C hm E) :
    UniformDatumLaw (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) :=
  ⟨initialChartRoomData C hm E, initialChart_uniformOn_of_roomLifts C hm E lifts⟩

end Hilbert16.CleanRoom
