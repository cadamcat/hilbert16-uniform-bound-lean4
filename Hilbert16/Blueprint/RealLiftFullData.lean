import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftCoherence
import Hilbert16.Blueprint.Pending.RealLiftForwardFamilies
import Hilbert16.Blueprint.Pending.RealLiftForwardProduction
import Hilbert16.Blueprint.Pending.RealLiftSubspaceProduction
import Hilbert16.Blueprint.RealLiftAnchorCopies
import Hilbert16.Blueprint.RealLiftAvailabilityCopies
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftGrowthCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Full packet data with the same selected physical determinations -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Preserve the intrinsic coherence order and its actual threshold selection.
Source: 04-calculus.tex:95–109,223–241,663–694,927–939. -/
def PacketCoherence.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {order : ℕ} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (K : PacketCoherence C order plan) :
    PacketCoherence (C.reselectRealLift L hL) order
      (fun R => (plan R).reselectRealLift C L hL) where
  identifies := packetCoherence_reselect_identifies C L hL order plan K
  identifies_flag := packetCoherence_reselect_identifies_flag C L hL order plan K

/-- Keep the old producer, its original common constants and histories.
Source: 03-separation.tex:78–112,1211–1287,1335–1374;
02-flags.tex:366–407,581–727; 04-calculus.tex:34–77,210–241,704–794. -/
def UniformForwardAnchorProduction.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    UniformForwardAnchorProduction (C.reselectRealLift L hL)
      (fun R => (plan R).reselectRealLift C L hL) (V.reselectRealLift C L hL plan) where
  targets := fun R => (U.targets R).map (PacketTargets.ofOriginalRealLift C L hL)
  growthBound := U.growthBound
  growthBound_sameShape := U.growthBound_sameShape
  rateConstant := U.rateConstant
  rateConstant_positive := U.rateConstant_positive
  certified := U.TransportCertificate (V' := V.reselectRealLift C L hL plan) id U.rateConstant
    U.growthBound
  certified_background := U.transport_certifiedBackground (V' := V.reselectRealLift C L hL plan)
    rfl id U.rateConstant U.growthBound fun _ => rfl
  certified_background_later := U.transport_certifiedBackground_later (V' := V.reselectRealLift C L hL plan)
    rfl id U.growthBound (fun _ => rfl) fun _ _ fit => fit
  certified_growth := fun _ _ h => h.2
  forward_families := UniformForwardAnchorProduction.reselectRealLift_forwardFamilies C L hL U
  produce := uniformForwardAnchor_reselect_produce C L hL plan V U
  next_growth := fun h R' hr words Q hQ =>
    (U.next_growth h R' hr words Q hQ).reselectRealLift C L hL
  subspace_produce := uniformForwardAnchor_reselect_subspace C L hL plan V U

/-- Full data retains the exact original plans, selected availability, forward
producer and response. A new complex seed is first read in the original core;
that original response is then copied with the same truncations and constants.
Source: 03-separation.tex:62–220; 04-calculus.tex:34–77,90–158,210–241. -/
def PacketData.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (D : PacketData C) : PacketData (C.reselectRealLift L hL) where
  regime := D.regime.reselectRealLift C L hL
  plan := fun R => (D.plan R).reselectRealLift C L hL
  familyRooms := D.familyRooms
  coherenceOrder := D.coherenceOrder
  coherence := D.coherence.reselectRealLift C L hL
  availability := D.availability.reselectRealLift C L hL D.plan
  uniform_forward_anchors := D.uniform_forward_anchors.reselectRealLift C L hL
  ordinary_room := D.ordinary_room
  independent_tests := fun R T => (D.independent_tests R (T.toOriginalRealLift C L hL)).map
    (IndependentAnchorTests.reselectRealLift C L hL)
  planned_response := fun R ι A h hr E =>
    (D.planned_response R ι A h hr (fun i => (E i).toOriginalRealLift C L hL)).reselectRealLift C L hL
  planned_transition := fun R ι A h hr E =>
    D.planned_transition R ι A h hr (fun i => (E i).toOriginalRealLift C L hL)
  planned_background := fun R ι A h hr E =>
    D.planned_background R ι A h hr (fun i => (E i).toOriginalRealLift C L hL)
  planned_growth := fun R ι A h hr E Q hQ =>
    (D.planned_growth R ι A h hr (fun i => (E i).toOriginalRealLift C L hL) Q hQ).reselectRealLift C L hL
  carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
  familyReserve := D.familyReserve
  familyReserve_nonnegative := D.familyReserve_nonnegative
  familyRooms_angular := fun R ι A admission E =>
    D.familyRooms_angular R ι A admission (fun i => (E i).toOriginalRealLift C L hL)

/-- Transport the explicitly supplied history tree, which can differ from
D.availability. Its history type, next operator and actual states are retained.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77. -/
def PacketPathSupply.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (D : PacketData C) (V : PacketPathSupply C D) :
    PacketPathSupply (C.reselectRealLift L hL) (D.reselectRealLift C L hL) :=
  PacketAvailability.reselectRealLift C L hL D.plan V

/-- Transport the explicitly supplied estimate selection, keeping that same
response and its exact original truncations. Its availability as input remains
conditional; no canonical estimate selection is substituted for it.
Source: 04-calculus.tex:34–42,101–127,141–158,245–277,1080–1105. -/
def PlannedPacketEstimates.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {D : PacketData C} (P : PlannedPacketEstimates D) :
    PlannedPacketEstimates (D.reselectRealLift C L hL) where
  response := fun R ι A h E =>
    (P.response R ι A h (fun i => (E i).toOriginalRealLift C L hL)).reselectRealLift C L hL
  transition := fun R ι A h E =>
    P.transition R ι A h (fun i => (E i).toOriginalRealLift C L hL)
  background := fun R ι A h E =>
    P.background R ι A h (fun i => (E i).toOriginalRealLift C L hL)

end Hilbert16.Blueprint
