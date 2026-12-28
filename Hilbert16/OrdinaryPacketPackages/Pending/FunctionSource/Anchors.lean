import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.PlanFit
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Regime
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.SourceFit
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.Pending.OverlayTransportAnchors
/-! # Uniform forward anchors of ordinary function source plans -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The concrete fitted-room production of the ordinary function source.
Its histories, certificate and request growth are the transported base data.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
def Input.forwardProduction (I : Input n b) (P : RealPacketField Tag F n b) :
    UniformForwardAnchorProduction (I.core P) (I.plan P) (I.availability P) :=
  PacketAvailability.ofPreparedEvaluationMap_uniformForwardAnchors_transport_of_fittedRooms
    P.data.availability P.data.uniform_forward_anchors (I.regime P)
    (I.restriction P) (I.map P) (fun R => (I.preplan P R).working)
    (fun R => (I.preplan P R).refines) (I.prep_controlsSame P) (fun _ _ ht _ => ht)
    (I.itemReceipt P)
    (I.plan_working P) (I.plan_comparisons P)
    (fun ι _ O hPO A E B => I.overlayBoundsOfBase P ι (O := O) hPO A E B)
    (I.map P).coverage (I.prep_roomFit P) (I.prep_keepsFittedRooms P)
    (fun _ _ => ⟨_, rfl⟩) (I.src_roomFit P)

/-- The fitted source preparation transports the actual base anchor families,
their histories and their growth constants to the function core.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
theorem Input.uniformAnchors (I : Input n b) (P : RealPacketField Tag F n b) :
    ∃ U : UniformForwardAnchorProduction (I.core P) (I.plan P) (I.availability P),
      ∀ L, U.growthBound L = (I.map P).growthTransport L
        (P.data.uniform_forward_anchors.growthBound (I.prepare L)) :=
  ⟨I.forwardProduction P, fun _ => rfl⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
