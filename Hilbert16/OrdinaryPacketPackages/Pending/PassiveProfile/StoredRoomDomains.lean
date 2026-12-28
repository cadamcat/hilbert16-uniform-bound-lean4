import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredOrdinaryData
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A stored scalar-profile family has precisely the original source bands
cut at its current common angular starts.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77,1089–1144. -/
/- Transport each current test through S.request/tests and the stored state
equation, as in passiveStoredProfileFamily_ordinaryData.
Its lift retains the restricted source geometry definitionally.
Read restriction.controlled.tests.domains and start from the actual tail.
Use old, source.request and source.tests to identify the original singleton. -/
theorem passiveStoredProfileFamily_roomDomains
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
    (old : ∀ a, (stored a).old = source.history a) :
    ∀ a sign j, ((S.family.test a).geometry.room sign j).domain =
      ((source.family.test a).geometry.room sign j).domain ∩
        {z : ℂ | (S.family.test a).geometry.commonStart < z.re} := by
  have h_room_dom : ∀ {N : ℕ} {sp : Space N} {req₁ req₂ : PacketRequest m N k sp} (hreq : req₁ = req₂)
      {t₁ : PacketTest F N sp req₁} {t₂ : PacketTest F N sp req₂}
      (h : HEq t₁ t₂) (sign : Bool) (j : Fin m),
      (t₁.geometry.room sign j).domain = (t₂.geometry.room sign j).domain := by
    intro N sp req₁ req₂ hreq t₁ t₂ h sign j
    cases hreq
    have heq : t₁ = t₂ := eq_of_heq h
    rw [heq]
  have h_common_start : ∀ {N : ℕ} {sp : Space N} {req₁ req₂ : PacketRequest m N k sp} (hreq : req₁ = req₂)
      {t₁ : PacketTest F N sp req₁} {t₂ : PacketTest F N sp req₂}
      (h : HEq t₁ t₂),
      t₁.geometry.commonStart = t₂.geometry.commonStart := by
    intro N sp req₁ req₂ hreq t₁ t₂ h
    cases hreq
    have heq : t₁ = t₂ := eq_of_heq h
    rw [heq]
  have h_hist (a : ℕ) : S.history a = e (.profile (stored a)) := by
    have hm := congr_arg e (members a)
    rw [e.apply_symm_apply] at hm
    exact hm
  have h_state (a : ℕ) : V.state (S.history a) = (stored a).tail.toState := by
    rw [h_hist a, state (.profile (stored a))]
    rfl
  intro a sign j
  have hS_dom := h_room_dom (S.request a) (S.tests a) sign j
  have hS_start := h_common_start (S.request a) (S.tests a)
  have hsource_dom := h_room_dom (source.request a) (source.tests a) sign j
  have hold_dom : (((V₀.state ((stored a).old)).family.test ()).geometry.room sign j).domain =
      (((V₀.state (source.history a)).family.test ()).geometry.room sign j).domain :=
    congr_arg (fun h => (((V₀.state h).family.test ()).geometry.room sign j).domain) (old a)
  have h_restr := ((stored a).tail.restriction.controlled.tests ()).domains sign j
  have h_restr_start := ((stored a).tail.restriction.controlled.tests ()).start
  have h_cut : (stored a).tail.cut = (S.family.test a).geometry.commonStart := by
    have h1 : ((V.state (S.history a)).family.test ()).geometry.commonStart =
        (S.family.test a).geometry.commonStart := hS_start
    rw [h_state a] at h1
    have h2 : ((stored a).tail.toState.family.test ()).geometry.commonStart =
        ((stored a).tail.restriction.controlled.family.test ()).geometry.commonStart := rfl
    rw [h2, h_restr_start] at h1
    exact h1
  have h_left : ((S.family.test a).geometry.room sign j).domain =
      (((stored a).tail.restriction.controlled.family.test ()).geometry.room sign j).domain := by
    have h1 : ((S.family.test a).geometry.room sign j).domain =
        (((V.state (S.history a)).family.test ()).geometry.room sign j).domain := hS_dom.symm
    rw [h1, h_state a]
    rfl
  rw [h_left, h_restr, hold_dom, hsource_dom, h_cut]

end Hilbert16.OrdinaryPacketPackages
