import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Continuation after selecting numerical responses

The continuation uses the same planned cuts, rooms and growth
constants after a datum chooses its numerical replies.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,110–122`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Planned response replacement preserves room-conditional continuation
when its admission, finite plans, coherence order, growth and carrier are retained. -/
theorem RoomComplexPathSupply.of_same_controls {D E : PacketData C}
    (plan : D.plan = E.plan) (order : D.coherenceOrder = E.coherenceOrder)
    (room : HEq D.familyRooms E.familyRooms)
    (growth : D.uniform_forward_anchors.growthBound = E.uniform_forward_anchors.growthBound)
    (path : RoomComplexPathSupply C D) (carrier : D.carrier = E.carrier := by rfl)
    (reserve : D.familyReserve = E.familyReserve := by rfl) :
    Nonempty (RoomComplexPathSupply C E) := by
  cases D
  cases E
  dsimp only at plan order room growth carrier reserve
  subst_vars
  refine ⟨{
    rooms := ⟨path.rooms.holds, path.rooms.family_of, path.rooms.selected_angular⟩
    evaluations := ⟨path.evaluations.accepts⟩
    ready := path.ready
    ready_exists := path.ready_exists
    ready_enlarge := path.ready_enlarge
    refines := path.refines
    retained_joins := path.retained_joins
    buffer_requests := path.buffer_requests
    safe_interval := path.safe_interval
    collar_window := path.collar_window
    order := path.order
    planned := path.planned
    controlled_response := ?_
    lifts := ?_ }⟩
  · intro R Q ready ι A seed covers rooms taylor
    obtain ⟨reply, admitted, room, taylor', ordinary, anchor, cuts, bound⟩ :=
      path.controlled_response R Q ready ι A seed covers rooms taylor
    refine ⟨reply, admitted, room, taylor', ordinary, anchor, cuts, ?_⟩
    simpa only [← growth] using bound
  · intro R Q ready ι A G admitted covers rooms taylor atoms order μ
    obtain ⟨K,H,threshold,lifts⟩ :=
      path.lifts R Q ready ι A G admitted covers rooms taylor atoms order μ
    refine ⟨K,H,threshold,?_⟩
    intro points anchor small far domain atomsDomain occurrences nonreal band ordinary
    obtain ⟨L, request, rooms', admits, liftedPrefix, zeros, constraints⟩ :=
      lifts points anchor small far domain atomsDomain occurrences nonreal band ordinary
    refine ⟨{
      request := L.request
      family := L.family
      evaluation := L.evaluation
      covers := L.covers
      order := L.order
      supply := L.supply
      history := L.history
      history_request := L.history_request
      history_test := L.history_test
      history_lifts := L.history_lifts
      freeLog := L.freeLog
      jets := L.jets
      input := L.input
      anchor := L.anchor
      ready := L.ready
      common_bound := L.common_bound
      small_jets := L.small_jets
      geometry_error := L.geometry_error
      polylog_bound := L.polylog_bound
      buffer_bound := L.buffer_bound
      domains := L.domains
      germs := L.germs }, request, rooms', admits, ⟨?_,liftedPrefix.bands⟩, zeros, constraints⟩
    simpa only [← growth] using liftedPrefix.growth

#print axioms RoomComplexPathSupply.of_same_controls

end Hilbert16.InversePackets.DatumEstimates
