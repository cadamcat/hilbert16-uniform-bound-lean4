import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.DerivativeTransport.AdmissionOverlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateCoherence
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePlannedResponses
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepSplit
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceRoomFit
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.OrdinaryPacketPackages.SourceControls.CoordinateResponse
import Hilbert16.PacketCalculus.Pending.OverlayTransportAnchors
/-!
# Packet data of the ordinary coordinate leaf

The coordinate leaf carries the regime witness of `P`, the overlay plans of its
source plans on the plans of `P`, the coherence order of `P`, the overlay
availability over the availability of `P` with the transported bounds, uniform
forward anchors at the transported growth constants, the independent tests of
`P` evaluated by the coordinate map, and planned responses.
Source: 03-separation.tex:62–220; 04-calculus.tex:34–77,90–158,210–285.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The transported coordinate production with its actual rate and certificate.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def coordinateTransportProduction (P : RealPacketField Tag F n b) (j : Fin n) :
    UniformForwardAnchorProduction (coordinateCore P j) (coordinatePlan P j)
      (coordinateAvailability P j) :=
  PacketAvailability.ofPreparedEvaluationMap_uniformForwardAnchors_transport_of_fittedRooms
    P.data.availability P.data.uniform_forward_anchors (coordinateRegime P j)
    (coordinateRestriction P j) (coordinateMap P j) (fun R => (coordinatePreplan P j R).working)
    (fun R => (coordinatePreplan P j R).refines) (coordinate_prep_controlsSame P j) (fun _ _ ht _ => ht)
    (coordinate_itemReceipt P j)
    (coordinatePlan_working P j) (coordinatePlan_comparisons P j)
    (fun ι _ O hPO A_base E_base B => coordinateBoundsOfBase P j ι (O := O) hPO A_base E_base B)
    (coordinateMap P j).coverage (coordinatePrep_roomFit P j) (coordinatePrep_keepsFittedRooms P j)
    (fun _ _ => ⟨_, rfl⟩) (coordinateSrc_roomFit P j)

/-- Uniform forward anchors of the coordinate availability at the growth
constants `|K| + coordinateGrowthConst b j`, `K` the base constant of the
prepared request. -/
theorem coordinate_uniformAnchors (P : RealPacketField Tag F n b) (j : Fin n) :
    ∃ U' : UniformForwardAnchorProduction (coordinateCore P j) (coordinatePlan P j)
        (coordinateAvailability P j),
      ∀ L, U'.growthBound L = (coordinateMap P j).growthTransport L
        (P.data.uniform_forward_anchors.growthBound ((coordinateMap P j).prepare L)) :=
  PacketAvailability.exists_ofPreparedEvaluationMap_uniform_forward_anchors_of_transport_of_fittedRooms
    P.data.availability P.data.uniform_forward_anchors (coordinateRegime P j)
    (coordinateRestriction P j) (coordinateMap P j) (fun R => (coordinatePreplan P j R).working)
    (fun R => (coordinatePreplan P j R).refines) (coordinate_prep_controlsSame P j) (fun _ _ ht _ => ht)
    (coordinate_itemReceipt P j)
    (coordinatePlan_working P j) (coordinatePlan_comparisons P j)
    (fun ι _ O hPO A_base E_base B => coordinateBoundsOfBase P j ι (O := O) hPO A_base E_base B)
    (coordinateMap P j).coverage (coordinatePrep_roomFit P j) (coordinatePrep_keepsFittedRooms P j)
    (fun _ _ => ⟨_, rfl⟩) (coordinateSrc_roomFit P j)

/-- The packet data of the ordinary coordinate leaf.
Source: 03-separation.tex:62–220; 04-calculus.tex:34–77,90–158,210–285. -/
def coordinateData (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketData (coordinateCore P j) where
  regime := coordinateRegime P j
  plan := coordinatePlan P j
  familyRooms := coordinateFamilyRooms P j
  coherenceOrder := P.data.coherenceOrder
  coherence := coordinate_coherence P j
  availability := coordinateAvailability P j
  uniform_forward_anchors := coordinateTransportProduction P j
  ordinary_room := fun _ t ht => P.data.ordinary_room _ t ht
  independent_tests := PlannedPacketRequest.ofOverlay_independent_tests P.data
    (coordinateRestriction P j) (coordinateMap P j) (coordinatePreplan P j)
    (coordinate_prep_controlsSame P j) (coordinateMap P j).coverage
  planned_response := coordinateResponseOf P j
  planned_transition := (coordinate_plannedResponses_numerical P j).choose_spec.1
  planned_background := (coordinate_plannedResponses_numerical P j).choose_spec.2.1
  planned_growth := fun R ι A h hr E L hL => by
    exact (coordinate_plannedResponses_numerical P j).choose_spec.2.2.1 R ι A h hr E L hL
  carrier := P.data.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
  familyReserve R := P.data.familyReserve (coordinatePrepare (coordinatePreplan P j R).working)
  familyReserve_nonnegative R :=
    P.data.familyReserve_nonnegative (coordinatePrepare (coordinatePreplan P j R).working)
  familyRooms_angular R ι A admission E :=
    P.data.familyRooms_angular (coordinatePrepare (coordinatePreplan P j R).working) ι
      (retypeFamily A) (Hilbert16.InversePackets.DatumEstimates.datumOverlayFamily_admitted admission)
      (coordinateBaseFlags P j R ι A E)

/-- The actual response installed in the coordinate datum retains the same
parent response's numerical metadata and collars. -/
theorem coordinateData_responseMetadata (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons) (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)) :
    CoordinateResponseMetadata P j R ι A hA hr E
      ((coordinateData P j).planned_response R ι A hA hr E) :=
  coordinateResponseOf_metadata P j R ι A hA hr E

end Hilbert16.OrdinaryPacketPackages
