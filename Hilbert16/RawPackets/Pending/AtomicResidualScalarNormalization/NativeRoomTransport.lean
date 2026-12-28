import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewItemDomainAnti
import Hilbert16.Blueprint.Pending.NewLabelAnti
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.FitTools
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeRetention
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.Retest.FormalArray
/-! # Native preparations with guarded room transport

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.FramePolynomial.NativeFiniteRooms
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Domain pullbacks pay every newly prepared source item. A preparation
that preserves explicit requirements needs no additional requirement guard. -/
theorem roomTransport_of_keeps
    (f : PacketRequest m n k b → PacketRequest m n k b)
    (hp : PreparationDomainPullbacks C f) (hk : KeepsRooms C f)
    (hr : ∀ R U, U ∈ (f R).ordinaryDomainRequirements ↔ U ∈ R.ordinaryDomainRequirements) :
    RoomTransport C f := by
  obtain ⟨Yk, hk⟩ := hk
  obtain ⟨Yp, hp⟩ := hp ItemDomainLists.empty
  obtain ⟨Y, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yk Yp
  refine ⟨Y, ?_⟩
  intro K L O hold hroom hreq hpay
  have hkept := hk K L
    (by rw [← hroom.1]; exact (refines_smaller hold))
    (by rw [← hroom.2]; exact (refines_larger hold))
    (fun U hu => by rw [← hroom.2]; exact hpay U (hleft K L U hu))
  refine ⟨hkept.1, hkept.2, ?_, ?_, ?_⟩
  · intro sign α hα hnew
    exact hpay _ (hright K L _ (hp K L _ (label_base C sign α hα
      (PacketRequest.NewLabel_anti C hold hnew))))
  · intro U hu hn
    exact hreq U ((hr L U).mp hu) hn
  · intro U hnew
    exact hpay _ (hright K L _ (hp K L _ (item_base C
      (PacketRequest.NewItemDomain_anti C hold hnew))))

end Hilbert16.RawPackets.ResidualNormalization
