import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Regime
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.SourceFit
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

end Hilbert16.OrdinaryPacketPackages.FunctionSource
