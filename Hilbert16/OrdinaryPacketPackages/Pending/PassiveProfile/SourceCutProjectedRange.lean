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
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredOrdinaryData
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredRoomDomains
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem packetTest_ordinary_value_of_heq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂}
    (h : HEq t₁ t₂) (z : ℂ) :
    t₁.ordinary.value z = t₂.ordinary.value z := by
  cases hreq
  have heq : t₁ = t₂ := eq_of_heq h
  rw [heq]

/-- A supplied source cut past the current profile bands inherits range in
the projection of the actual ordinary room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,1089–1144. -/
/- Use the supplied source restriction's exact domain intersection and cut_ge
to enter the current passive band via passiveStoredProfileFamily_roomDomains.
Apply the supplied current range there. StoredOrdinaryData gives global
ordinary projection to the old singleton; source.request/tests identify its
value, and restriction.ordinary identifies the cut source value. -/
theorem passiveStoredProfileFamily_sourceCut_projectedRange
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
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
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (values : ∀ a sign j z, z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ O.larger) :
    ∀ a sign j z, z ∈ ((B.test a).geometry.room sign j).domain →
      (B.test a).ordinary.value z ∈ (passiveProjectedRoom r O).larger := by
  have h_proj := (passiveStoredProfileFamily_ordinaryData P q r V₀ V e state rateConstant R S stored members).2.2.2
  have h_rooms := passiveStoredProfileFamily_roomDomains P q r V₀ V e state rateConstant R S W source stored members old
  intro a sign j z hz
  have hz_dom : z ∈ ((source.family.test a).geometry.room sign j).domain ∩ {w : ℂ | cut a < w.re} := by
    rw [← (restriction a).domains sign j]
    exact hz
  have hz_re : (S.family.test a).geometry.commonStart < z.re :=
    lt_of_le_of_lt (cut_ge a) hz_dom.2
  have hz_S_dom : z ∈ ((S.family.test a).geometry.room sign j).domain := by
    rw [h_rooms a sign j]
    exact ⟨hz_dom.1, hz_re⟩
  have h_val_large : (S.family.test a).ordinary.value z ∈ O.larger :=
    values a sign j z hz_S_dom
  have h_val_proj : passiveOrdinaryProjection (𝕜 := ℂ) n q ((S.family.test a).ordinary.value z) =
      (B.test a).ordinary.value z := by
    rw [h_proj a z, old a]
    have h_src_val := packetTest_ordinary_value_of_heq (source.request a) (source.tests a) z
    rw [h_src_val]
    exact congr_arg (·.value z) (restriction a).ordinary.symm
  exact ⟨(S.family.test a).ordinary.value z, h_val_large, h_val_proj⟩

end Hilbert16.OrdinaryPacketPackages
