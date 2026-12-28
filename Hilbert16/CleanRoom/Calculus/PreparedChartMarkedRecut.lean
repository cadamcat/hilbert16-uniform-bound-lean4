import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.EvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.ResponseInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-! # The marked continuation of a restricted frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates
open private cut_refines restriction_lift from Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

private def productSupplyRooms (D : ProductRoom C) (P : PacketData C)
    (regime : PacketRegimeWitness D.core) (rooms : SupplyRooms C P) :
    SupplyRooms D.core (D.restrictedData P regime) where
  holds R := rooms.holds (D.cut R)
  family_of R := rooms.family_of (D.cut R)
  selected_angular R ι A admitted seed :=
    rooms.selected_angular (D.cut R) ι A admitted (fun i => D.ofFlagEval (seed i))

/-- Cutting the product room preserves the actual marked lift at every
accepted complex sample, including the carried histories and the
ordinary-plane constraints.
Source: `04-calculus.tex:46–77,223–241,663–673,695–817`;
`05-elimination.tex:35–39`. -/
theorem MarkedSamples.on_product (D : ProductRoom C) (P : PacketData C)
    (regime : PacketRegimeWitness D.core) {V : RoomComplexPathSupply C P}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) :
    MarkedSamples mark (productSupplyRooms D P regime V.rooms)
      (restrictionEvaluationRooms D P regime V.evaluations) (fun R Q => V.ready (D.cut R) (D.cut Q)) := by
  intro R Q ready ι A E accepted covers room taylor atoms order μ
  obtain ⟨K, H, names, sample⟩ :=
    marked (D.cut R) (D.cut Q) ready ι A (fun i => D.ofEval (E i))
      accepted covers room taylor (atoms.map D.ofAtom) order μ
  refine ⟨K, H, names, fun points inside => ?_⟩
  have source : SamplePoints (data := P) (D.cut R) (Q := D.cut Q) A (fun i => D.ofEval (E i)) (atoms.map D.ofAtom) μ H points := by
    refine ⟨inside.anchor, inside.jets, inside.ready, inside.domain, ?_, ?_,
      inside.nonreal, inside.incident, inside.ordinary⟩
    · intro i a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact (D.ofAtom_domain (E i) a').symm ▸ inside.inside i a' ha'
    · intro i a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      cases a' <;> exact inside.occurs i _ ha'
  obtain ⟨L, requested, enters, accepted, initialBounds, carried, marks, zero, relations⟩ := sample points source
  rcases L with ⟨request, family, evaluation, covers, order, supply, history,
    history_request, history_test, history_lifts, freeLog, jets, input, anchor, ready,
    common_bound, small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩
  dsimp only at requested
  subst request
  refine ⟨restriction_lift D P regime (Q := Q)
    ⟨D.cut R, family, evaluation, covers, order, supply, history, history_request,
      history_test, history_lifts, freeLog, jets, input, anchor, ready, common_bound,
      small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩ R rfl,
    rfl, enters, accepted, ⟨fun h U hU => D.toLabelGrowth (initialBounds.growth h U hU), initialBounds.bands⟩,
    carried, marks, zero, relations⟩

private def productMarkedSupply (D : ProductRoom C) (P : PacketData C)
    (regime : PacketRegimeWitness D.core) (V : RoomComplexPathSupply C P)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) :
    RoomComplexPathSupply D.core (D.restrictedData P regime) where
  rooms := productSupplyRooms D P regime V.rooms
  evaluations := restrictionEvaluationRooms D P regime V.evaluations
  ready R Q := V.ready (D.cut R) (D.cut Q)
  ready_exists R := by
    obtain ⟨Q, hQ⟩ := V.ready_exists (D.cut R)
    exact ⟨Q, V.ready_enlarge _ _ _ hQ (D.refines_cut Q) rfl (fun _ hp => hp) le_rfl le_rfl⟩
  ready_enlarge _ _ _ ready refines joins buffers safe collar :=
    V.ready_enlarge _ _ _ ready (cut_refines D refines) joins buffers safe collar
  refines R Q ready := (D.refines_cut R).trans (V.refines _ _ ready)
  retained_joins R Q ready := V.retained_joins (D.cut R) (D.cut Q) ready
  buffer_requests R Q ready := V.buffer_requests (D.cut R) (D.cut Q) ready
  safe_interval R Q ready := V.safe_interval (D.cut R) (D.cut Q) ready
  collar_window R Q ready := V.collar_window (D.cut R) (D.cut Q) ready
  order _ _ ready := V.order _ _ ready
  planned R Q ready := (restriction_planned_controls_iff D P regime R Q).mpr (V.planned _ _ ready)
  controlled_response R Q ready ι A seed covers room taylor := by
    obtain ⟨Rs, accepted, rooms, jets, ordinary, anchor, cuts, growth, kept⟩ :=
      V.controlled_response (D.cut R) (D.cut Q) ready ι A
        (fun i => D.ofFlagEval (seed i)) covers room taylor
    exact ⟨restrictionResponse D Rs, accepted, rooms, jets,
      restrictionResponse_ordinary D Rs ordinary, restrictionResponse_anchor_later D Rs anchor, cuts,
      fun L more => D.toLabelGrowth (growth L (D.growthExtension_cut more)), kept⟩
  lifts R Q ready ι A E accepted covers room taylor atoms order μ := by
    obtain ⟨K, H, names, sample⟩ :=
      marked.on_product D P regime R Q ready ι A E accepted covers room taylor atoms order μ
    refine ⟨K, H, names, ?_⟩
    intro points anchor small far domain inside occurs nonreal incident ordinary
    obtain ⟨L, req, inRoom, accepts, bounds, _, _, zero, relations⟩ :=
      sample points ⟨anchor, small, far, domain, inside, occurs, nonreal, incident, ordinary⟩
    exact ⟨L, req, inRoom, accepts, bounds, zero, relations⟩

/-- The restricted context retains its family carrier, histories and
complex reads at the original path marks.
Source: `04-calculus.tex:46–77,223–241,623–652,663–673`;
`05-elimination.tex:35–39`. -/
theorem RetainedContinuation.on_product (D : ProductRoom C) {P : PacketData C}
    (regime : PacketRegimeWitness D.core) (continued : RetainedContinuation P mark) :
    RetainedContinuation (D.restrictedData P regime) mark := by
  obtain ⟨V, marked⟩ := continued.continued
  exact ⟨fun R ι A rooms => continued.angular (D.cut R) ι A rooms,
    continued.histories, productMarkedSupply D P regime V marked, marked.on_product D P regime⟩

#print axioms MarkedSamples.on_product
#print axioms RetainedContinuation.on_product

end Hilbert16.CleanRoom.JointGrowth
