import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomTransportCertificate
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushShape
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The retained original profile certificate supplies the unchanged global
transport certificate on the actual-room availability.
Source: 03-separation.tex:91–112;04-calculus.tex:288–304,746–784. -/
/- Unpack the SAME original B/O/range witnesses and rewrite the request,
family and evaluation identities. Apply passiveActualRoom_transportCertificate
to the original global certificate. Its shape invariance is derived from
passivePushRequest_sameShape and U0.growthBound_sameShape; the history
projection is the composition of room-copy old and stored old. -/
theorem passiveActualRoom_rangeCertifiedTransport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily (passiveActualRoomAvailability V) U₀.rateConstant R)
    (certified : PassiveActualRoomRangeCertified P q r V₀ V e U₀ R S) :
    U₀.TransportCertificate (V' := passiveActualRoomAvailability V)
      (fun h : PassiveActualRoomHistory V => (e.symm h.old).old) U₀.rateConstant
      (fun L => U₀.growthBound (passivePushRequest r L)) R S := by
  rcases certified with ⟨R₀, B, O, values, rfl, -, -, hfam, heval, himage, hstored⟩
  exact passiveActualRoom_transportCertificate U₀ (fun h => (e.symm h).old) U₀.rateConstant
    (fun Q => U₀.growthBound (passivePushRequest r Q))
    (fun L L' h => U₀.growthBound_sameShape _ _ (passivePushRequest_sameShape r h))
    R₀ B hstored.1.1.1 O values S (eq_of_heq hfam) heval himage

end Hilbert16.OrdinaryPacketPackages
