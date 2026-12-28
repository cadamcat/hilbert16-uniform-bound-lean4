import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Use (plan (withUniformCaps R 1 zero_lt_one)).refines.
Every component except maximumJoinEpsilon is the same component of R
and of its unit-cap representative. For the cap component use min_le_left.
The ordinary room and ordinary domain requirements are copied unchanged
from the computed plan. Source: 04-calculus.tex:34–54,288–310.
-/
theorem canonicalWorking_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (R : PacketRequest m n k b) :
    R.Refines (canonicalWorking plan R) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, hs, hl, hreq⟩ :=
    (plan (withUniformCaps R 1 zero_lt_one)).refines
  exact ⟨h1, h2, h3, h4, h5, fun _ => min_le_left _ _, h7, h8, h9, h10, h11, hs, hl, hreq⟩

end Hilbert16.PacketCalculus.SourceDemand
