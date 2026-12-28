import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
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
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Anchors
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Coherence
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Regime
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Responses
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Retype
/-! # Packet data for an ordinary holomorphic function -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The same fitted plans carry a saturated regime, coherent evaluations,
actual path availability, uniform anchors and planned responses.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,210–285,623–652. -/
def Input.data (I : Input n b) (P : RealPacketField Tag F n b) : PacketData (I.core P) where
  regime := I.regime P
  plan := I.plan P
  coherenceOrder := P.data.coherenceOrder
  coherence := function_coherence P I
  availability := I.availability P
  uniform_forward_anchors := I.forwardProduction P
  ordinary_room := by
    intro R t ht
    exact (fittedSourcePlan (I.core P) R (I.sourceRadius P R)
      (I.sourceRadius_pos P R)).ordinary_source t
        ((I.preplan_refines_base P R).2.2.2.2.2.2.2.2.2.2.2.2.1 ht)
  independent_tests := PlannedPacketRequest.ofOverlay_independent_tests P.data
    (I.restriction P) (I.map P) (I.preplan P) (I.prep_controlsSame P) (I.map P).coverage
  familyRooms := I.familyRooms P
  planned_response := I.response P
  planned_transition := by
    intro R ι A h hr E t ht
    exact I.responseOfBase_transition P
      (P.data.planned_response (I.prepare (I.preplan P R).working) ι (retypeFamily A)
        h hr (fun i => flagToCore (E i))) t ht
  planned_background := by
    intro R ι A h hr E node sign l t ht matchAt
    exact (I.responseOfBase_background P
      (P.data.planned_response (I.prepare (I.preplan P R).working) ι (retypeFamily A)
        h hr (fun i => flagToCore (E i))) node sign l t ht matchAt).trans
      (P.data.planned_background (I.prepare (I.preplan P R).working) ι (retypeFamily A)
        h hr (fun i => flagToCore (E i)) node sign l t
          ((I.preplan_refines_base P R).2.2.2.2.2.2.1 t ht) matchAt)
  planned_growth := by
    intro R ι A h hr E L hL
    exact I.response_growth P R ι A h hr E L hL
  carrier := P.data.carrier.transfer _ (by rw [I.core_realDomain P]; exact Set.inter_subset_left) (fun _ _ => rfl) fun _ _ => rfl
  familyReserve R := P.data.familyReserve (I.prepare (I.preplan P R).working)
  familyReserve_nonnegative R := P.data.familyReserve_nonnegative (I.prepare (I.preplan P R).working)
  familyRooms_angular R ι A admission E :=
    P.data.familyRooms_angular (I.prepare (I.preplan P R).working) ι (retypeFamily A)
      (Hilbert16.InversePackets.DatumEstimates.datumOverlayFamily_admitted admission) (fun i => flagToCore (E i))

end Hilbert16.OrdinaryPacketPackages.FunctionSource
