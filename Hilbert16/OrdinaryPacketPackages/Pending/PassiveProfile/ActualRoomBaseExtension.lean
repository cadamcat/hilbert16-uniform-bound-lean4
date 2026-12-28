import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan}

/-- A later request after replacing a room still extends the original
finite request. Source: 03-separation.tex:91–112;04-calculus.tex:101–158. -/
/- Copy all non-room demands from the supplied extension.
Compose both new-room inclusions with the history's smaller/larger inclusions.
All remaining later-request clauses use only unchanged demands and controls. -/
theorem passiveActualRoom_baseExtension (h : PassiveActualRoomHistory V)
    (R' : PacketRequest m n k b) (later : LaterRequestExtension h.state.request R') :
    LaterRequestExtension (V.state h.old).request R' := by
  rcases later with ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩,
    hmax, hang, hsafe, hcol, hnorm⟩
  exact ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb,
    hs.trans h.smaller, hg.trans h.larger, hreq⟩,
    hmax, hang, hsafe, hcol, hnorm⟩

end Hilbert16.OrdinaryPacketPackages
