import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Repackaging actual profile scalars preserves the current scalar strips
and the common derivative bound on the same rooms.
Source: 04-calculus.tex:46–77,746–784. -/
/- Apply each guarded strip at the actual stored member with equality rfl.
Transport its two fields using the domain and half-width identities.
Keep the single derivative constant chosen before every member and point,
and transport the derivative along the full value-function identity. -/
theorem passiveStoredProfileRoomControls_of_reification
    {Tag : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (domain : ∀ a, (scalar a).domain = (stored a).scalar.domain)
    (value : ∀ a, (scalar a).value = (stored a).scalar.value)
    (width : ∀ a, (scalar a).halfWidth = (stored a).scalar.halfWidth)
    (region : ℕ → Bool → Fin m → Set ℂ) (commonStart : ℕ → ℝ)
    (room : PassiveStoredInitialRoomControls P q r V₀
      (fun a => .profile (stored a)) region commonStart) :
    ScalarInitialRoomControls scalar region commonStart := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a z hz_re hz_im
    rw [domain a]
    rw [width a] at hz_im
    exact (room.1 a (stored a) rfl).forward_strip () z hz_re hz_im
  · intro a sign j z hz
    rw [width a]
    exact (room.1 a (stored a) rfl).room_width () sign j z hz
  · obtain ⟨D, hD⟩ := room.2
    refine ⟨D, fun a sign j z hz => ?_⟩
    rw [value a]
    exact hD a (stored a) rfl sign j z hz

end Hilbert16.OrdinaryPacketPackages
