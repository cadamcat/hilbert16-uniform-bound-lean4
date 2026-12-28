import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ReifiedRoomControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ReifiedScalars
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScalarControlRestriction
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A retained scalar can advertise the current forward strip's start while
keeping its whole domain, global functions, strip width and finite controls.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,746–784. -/
/- Reify the supplied stored scalars at N using the existing constructor.
Use the given current room controls to transport their forward-strip laws.
Copy each reified ordinary test with start := commonStart a and the supplied
forward_domain proof; retain domain, functions and half-width exactly.
Transport all-order scalar controls along the unchanged domain and functions.
Apply the proved reified-room helper to obtain the same current-room controls. -/
theorem passiveStoredProfileScalars_at_order_and_start_exists
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    {forward : ℕ → ℝ}
    (realControls : PassiveStoredRealControls P q r V₀
      (fun a => .profile (stored a)) forward)
    (taylorControls : PassiveStoredTaylorControls P q r V₀
      (fun a => .profile (stored a)) forward)
    (region : ℕ → Bool → Fin m → Set ℂ) (commonStart : ℕ → ℝ)
    (room : PassiveStoredInitialRoomControls P q r V₀
      (fun a => .profile (stored a)) region commonStart) (N : ℕ) :
    ∃ scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N,
      (∀ a, (scalar a).domain = (stored a).scalar.domain ∧
        (scalar a).value = (stored a).scalar.value ∧
        (scalar a).real_reference = (stored a).scalar.real_reference ∧
        (scalar a).start = commonStart a ∧
        (scalar a).halfWidth = (stored a).scalar.halfWidth) ∧
      ScalarForwardRealControls scalar forward ∧
      ScalarInitialRoomControls scalar region commonStart := by
  obtain ⟨reified, hreified_ident, hreified_controls⟩ :=
    passiveStoredProfileScalars_at_order_exists P q r V₀ stored realControls taylorControls N
  let scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N := fun a =>
    { reified a with
      start := commonStart a
      forward_domain := fun z hz_re hz_im => by
        have hstrip := (room.1 a (stored a) rfl).forward_strip () z hz_re
        rw [(hreified_ident a).2.2.2.2] at hz_im
        have hz_stored := hstrip hz_im
        rw [← (hreified_ident a).1] at hz_stored
        exact hz_stored }
  have hident : ∀ a,
      (scalar a).domain = (stored a).scalar.domain ∧
      (scalar a).value = (stored a).scalar.value ∧
      (scalar a).real_reference = (stored a).scalar.real_reference ∧
      (scalar a).start = commonStart a ∧
      (scalar a).halfWidth = (stored a).scalar.halfWidth := fun a =>
    ⟨(hreified_ident a).1, (hreified_ident a).2.1,
      (hreified_ident a).2.2.1, rfl, (hreified_ident a).2.2.2.2⟩
  have hcontrols : ScalarForwardRealControls scalar forward :=
    scalarForwardRealControls_restrict reified scalar hreified_controls
      (fun _ => rfl) (fun _ => rfl) (fun _ _ hx => hx)
  have hroom : ScalarInitialRoomControls scalar region commonStart :=
    passiveStoredProfileRoomControls_of_reification P q r V₀ stored scalar
      (fun a => (hident a).1) (fun a => (hident a).2.1) (fun a => (hident a).2.2.2.2)
      region commonStart room
  exact ⟨scalar, hident, hcontrols, hroom⟩

end Hilbert16.OrdinaryPacketPackages

