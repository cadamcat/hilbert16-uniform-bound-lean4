import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredOrdinaryData
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredRoomDomains
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A retained scalar profile keeps its full ordinary-room range on any
later source bands contained in a supplied cut past the current passive starts.
Source: 03-separation.tex:91–112; 04-calculus.tex:40–77,1089–1144. -/
/- Use the actual restriction domains and cut_ge to place each later point
in the current passive band by passiveStoredProfileFamily_roomDomains.
The current values hypothesis then gives full ordinary-room membership.
Rewrite the globally retained profile value using scalar_value and the
first conclusion of passiveStoredProfileFamily_ordinaryData. No projection
of the ordinary room or existence of a source continuation is used. -/
theorem passiveStoredProfileFamily_retainedSourceRange
    {Tag : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (rateConstant : ℝ)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V rateConstant R)
    (W : PacketRequest m n k b)
    (source : SelectedHistoryFamily V₀ rateConstant W)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    (members : ∀ a, e.symm (S.history a) = .profile (stored a))
    (old : ∀ a, (stored a).old = source.history a)
    (cut anchor : ℕ → ℝ)
    (B : ControlledPacketTests F b W ℕ)
    (restriction : ∀ a, PacketTestStartRestriction
      (source.family.test a) (B.test a) (cut a) (anchor a))
    (cut_ge : ∀ a, (S.family.test a).geometry.commonStart ≤ cut a)
    (W' : PacketRequest m n k b)
    (C : ControlledPacketTests F b W' ℕ)
    (domains : ∀ a sign j,
      ((C.test a).geometry.room sign j).domain ⊆
        ((B.test a).geometry.room sign j).domain)
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (scalar_value : ∀ a, (scalar a).value = (stored a).scalar.value)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (values : ∀ a sign j z, z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ O.larger) :
    ∀ a sign j z, z ∈ ((C.test a).geometry.room sign j).domain →
      profiledOrdinaryValue (Fin.append b r) (stored a).target
        ((scalar a).value z 0) ∈ O.larger := by
  intro a sign j z hz
  have hzB : z ∈ ((B.test a).geometry.room sign j).domain := domains a sign j hz
  have h_restr := (restriction a).domains sign j
  rw [h_restr] at hzB
  have hz_source : z ∈ ((source.family.test a).geometry.room sign j).domain := hzB.1
  have hz_cut : cut a < z.re := hzB.2
  have h_start_lt : (S.family.test a).geometry.commonStart < z.re :=
    lt_of_le_of_lt (cut_ge a) hz_cut
  have hz_inter : z ∈ ((source.family.test a).geometry.room sign j).domain ∩
      {z : ℂ | (S.family.test a).geometry.commonStart < z.re} := ⟨hz_source, h_start_lt⟩
  have h_room_dom := passiveStoredProfileFamily_roomDomains P q r V₀ V e state
    rateConstant R S W source stored members old a sign j
  have hzS : z ∈ ((S.family.test a).geometry.room sign j).domain := by
    rw [h_room_dom]
    exact hz_inter
  have h_val_mem := values a sign j z hzS
  have h_ord := (passiveStoredProfileFamily_ordinaryData P q r V₀ V e state
    rateConstant R S stored members).1 a z
  rw [← scalar_value a] at h_ord
  rw [h_ord] at h_val_mem
  exact h_val_mem

end Hilbert16.OrdinaryPacketPackages
