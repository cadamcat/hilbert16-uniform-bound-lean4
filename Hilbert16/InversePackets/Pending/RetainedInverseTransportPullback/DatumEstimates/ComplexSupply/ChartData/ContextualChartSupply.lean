import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
import Hilbert16.FramePolynomial.Pending.ChartRoomContinuation
/-! # Complex continuation on selected chart paths -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination Hilbert16.RawPackets

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : ScalarKernel a} {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- A chart response uses the datum with its own chart rooms.
Source: `04-calculus.tex:46–77,108–133`. -/
def chartFramePacket_contextualData (P : ChartFramePacket A word E V)
    (_rooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) :
    PacketData P.core :=
  P.data

/-- Finite responses retain chart membership and background evaluations.
The continuation supplies admissible output evaluations in the same
chart and preserves the chosen angle at every retained input join.
Source: `03-separation.tex:91–112,142–147`,
`04-calculus.tex:34–77,95–133,223–241,663–794`. -/
def chartFramePacket_contextualPathSupply (P : ChartFramePacket A word E V)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (retained : PlannedResponseStartRestrictions P.data)
    (planned : ChartFramePlannedResponse P.regular P.data (fun _ : Empty => P.core))
    (copies : ∀ sign α,
      let g := P.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
        g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r) :
    { supply : RoomComplexPathSupply P.core (chartFramePacket_contextualData P rooms) //
      supply.rooms = chartSupplyRooms P.data E rooms ∧
      ChartRoomLifts P.data E supply.evaluations supply.ready } := by
  let D := chartFramePacket_contextualData P rooms
  have paths := Hilbert16.FramePolynomial.chartRoom_continuation.2.1 P rooms copies
  refine ⟨{
    rooms := chartSupplyRooms P.data E rooms
    evaluations := ⟨fun _ _ _ eval => ∀ i, ChartFrameBackgroundEvaluation E P.regular (eval i)⟩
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
    controlled_response := ?_
    lifts := ?_ }, rfl, paths⟩
  · intro R Q _ ι B seed covers contextual taylor
    have chart : ∀ i, ChartTestRooms E (B.test i) := contextual.1
    have admission := (rooms Q ι B).2 chart
    obtain ⟨start, anchor, restriction⟩ := retained Q ι B covers admission seed
    have background := (planned Q ι B covers admission seed).2.2.1
    obtain ⟨response, outputChart, taylor', ordinary, hcuts, hbackground, hgrowth, anchor',
      receipts, keeps⟩ :=
      chartFramePacket_controlled_response_planned_receipt P rooms Q ι B seed covers chart taylor
        True (fun _ => ⟨start, anchor, restriction, background⟩)
    have outputData := receipts trivial
    exact ⟨response, fun i => (outputData i).2.2,
      FixedChartRooms.response contextual response keeps outputChart,
      taylor', ordinary, anchor', ⟨hcuts, hbackground⟩, hgrowth, keeps⟩
  · intro R Q ready ι T ev accepted covered fixed control atoms order μ
    obtain ⟨K, H, paid, make⟩ :=
      paths R Q ready ι T ev accepted covered fixed control atoms order μ
    refine ⟨K, H, paid, ?_⟩
    intro points anchor small far domain samples occurrences nonreal angular inside
    obtain ⟨lifted, request, selected, _, rest⟩ :=
      make points anchor small far domain samples occurrences nonreal angular inside
    exact ⟨lifted, request, selected, rest⟩

end Hilbert16.InversePackets.DatumEstimates
