import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ReifiedStartScalars
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredOrdinaryData
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredSourceAnchors
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem packetTest_ordinary_domain_of_requestEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (requestEq : R = R')
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : HEq T T') :
    T.ordinary.domain = T'.ordinary.domain := by
  subst requestEq
  cases eq_of_heq h
  rfl

private theorem packetTest_ordinary_value_of_requestEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (requestEq : R = R')
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : HEq T T') (z : ℂ) :
    T.ordinary.value z = T'.ordinary.value z := by
  subst requestEq
  cases eq_of_heq h
  rfl

/-- One certified source tuple and bounded target family supply the actual
stored scalar at every later finite order, with its advertised start normalized
to the current geometry and all global ordinary identities retained.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:40–77,725–729,746–784. -/
/- Extract the SAME source/outer tuple and real margin from the certificate.
Choose stored members from its all-profile clause; fix the supplied target K.
Rewrite its guarded real, Taylor and current-room controls at those members.
Use ordinaryData and ImageAlong plus source.request/tests for global identities.
For each N call the normalized-start scalar helper and copy those identities;
keep the source tuple, stored members and target bound chosen before N. -/
theorem passiveStoredRangeCertified_reification_exists
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R)
    (certified : PassiveStoredRangeCertified P q r V₀ V e U₀ R S) :
    ∃ (R₀ : PacketRequest m (n + q) k (Fin.append b r))
      (W : PacketRequest m n k b) (source : SelectedHistoryFamily V₀ U₀.rateConstant W)
      (stored : ℕ → PassiveProfileHistory P q r V₀) (K : ℝ),
      R = passiveWorkingRequest r R₀ W ∧
      (passivePushRequest r R₀).Refines W ∧
      source.ImageAlong (fun h => (e.symm h).old) S ∧ U₀.certified W source ∧
      (∀ a, e.symm (S.history a) = .profile (stored a)) ∧
      (∀ a, (stored a).old = source.history a) ∧
      0 ≤ K ∧ (∀ a, ‖(stored a).target - Fin.append b r‖ ≤ K) ∧
      (∀ a, (S.family.test a).workingAnchor = (source.family.test a).workingAnchor) ∧
      (∀ a (u : ℝ), (S.family.test a).geometry.commonStart < u →
        dist (passivePartC ((S.family.test a).ordinary.value (u : ℂ)))
          (fun j => (r j : ℂ)) ≤ R₀.ordinary.slack / 4) ∧
      ∀ N : ℕ, ∃ scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N,
        (∀ a, (scalar a).domain = (stored a).scalar.domain ∧
          (scalar a).value = (stored a).scalar.value ∧
          (scalar a).real_reference = (stored a).scalar.real_reference ∧
          (scalar a).start = (S.family.test a).geometry.commonStart ∧
          (scalar a).halfWidth = (stored a).scalar.halfWidth) ∧
        ScalarForwardRealControls scalar (fun a => (S.family.test a).geometry.commonStart) ∧
        ScalarInitialRoomControls scalar
          (fun a sign j => ((S.family.test a).geometry.room sign j).domain)
          (fun a => (S.family.test a).geometry.commonStart) ∧
        (∀ a z, (S.family.test a).ordinary.value z =
          profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0)) ∧
        (∀ a u j, (S.family.test a).ordinary.real_reference u j =
          Fin.append b r j + (scalar a).real_reference u 0 *
            ((stored a).target j - Fin.append b r j)) ∧
        (∀ a, (S.family.test a).ordinary.domain =
          (scalar a).domain ∩ (source.family.test a).ordinary.domain) ∧
        (∀ a z, passiveOrdinaryProjection (𝕜 := ℂ) n q
          (profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0)) =
            (source.family.test a).ordinary.value z) := by
  obtain ⟨hcontrolled, hprofile, R₀, W, source, hR, hrefines, himage, hcert, hslack⟩ := certified
  obtain ⟨stored, hstored⟩ := Classical.axiomOfChoice hprofile
  obtain ⟨hcert_sync, hreal, htarget, htaylor, _, hroom⟩ := hcontrolled
  obtain ⟨K, hK_nonneg, hK_bound⟩ := htarget
  have htarget_bound : ∀ a, ‖(stored a).target - Fin.append b r‖ ≤ K := fun a =>
    hK_bound a (stored a) (hstored a)
  have hold : ∀ a, (stored a).old = source.history a := fun a => by
    have h : (e.symm (S.history a)).old = source.history a := himage.1 a
    rw [hstored a] at h
    exact h
  have hanchors : ∀ a, (S.family.test a).workingAnchor = (source.family.test a).workingAnchor :=
    passiveStoredCertified_anchors_eq P q r V₀ V e state U₀ R S W source hcert_sync himage
  have hdata := passiveStoredProfileFamily_ordinaryData P q r V₀ V e state U₀.rateConstant R S stored hstored
  rcases hdata with ⟨hval, href, hdom, hproj⟩
  have hhistory : (fun a => e.symm (S.history a)) = (fun a => .profile (stored a)) := funext hstored
  have hreal' : PassiveStoredRealControls P q r V₀ (fun a => .profile (stored a))
      (fun a => (S.family.test a).geometry.commonStart) := by
    rw [← hhistory]
    exact hreal
  have htaylor' : PassiveStoredTaylorControls P q r V₀ (fun a => .profile (stored a))
      (fun a => (S.family.test a).geometry.commonStart) := by
    rw [← hhistory]
    exact htaylor
  have hroom' : PassiveStoredInitialRoomControls P q r V₀ (fun a => .profile (stored a))
      (fun a sign j => ((S.family.test a).geometry.room sign j).domain)
      (fun a => (S.family.test a).geometry.commonStart) := by
    rw [← hhistory]
    exact hroom
  have hscalars : ∀ N : ℕ, ∃ scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N,
      (∀ a, (scalar a).domain = (stored a).scalar.domain ∧
        (scalar a).value = (stored a).scalar.value ∧
        (scalar a).real_reference = (stored a).scalar.real_reference ∧
        (scalar a).start = (S.family.test a).geometry.commonStart ∧
        (scalar a).halfWidth = (stored a).scalar.halfWidth) ∧
      ScalarForwardRealControls scalar (fun a => (S.family.test a).geometry.commonStart) ∧
      ScalarInitialRoomControls scalar
        (fun a sign j => ((S.family.test a).geometry.room sign j).domain)
        (fun a => (S.family.test a).geometry.commonStart) ∧
      (∀ a z, (S.family.test a).ordinary.value z =
        profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0)) ∧
      (∀ a u j, (S.family.test a).ordinary.real_reference u j =
        Fin.append b r j + (scalar a).real_reference u 0 *
          ((stored a).target j - Fin.append b r j)) ∧
      (∀ a, (S.family.test a).ordinary.domain =
        (scalar a).domain ∩ (source.family.test a).ordinary.domain) ∧
      (∀ a z, passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0)) =
          (source.family.test a).ordinary.value z) := fun N => by
    obtain ⟨scalar, hscalar_ident, hscalar_controls, hscalar_room⟩ :=
      passiveStoredProfileScalars_at_order_and_start_exists P q r V₀ stored hreal' htaylor'
        (fun a sign j => ((S.family.test a).geometry.room sign j).domain)
        (fun a => (S.family.test a).geometry.commonStart) hroom' N
    have hval_a : ∀ a z, (S.family.test a).ordinary.value z =
        profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0) := fun a z => by
      have hval_eq : (stored a).scalar.value z 0 = (scalar a).value z 0 := by
        rw [(hscalar_ident a).2.1]
      rw [hval a z, hval_eq]
    have href_a : ∀ a u j, (S.family.test a).ordinary.real_reference u j =
        Fin.append b r j + (scalar a).real_reference u 0 *
          ((stored a).target j - Fin.append b r j) := fun a u j => by
      have href_eq : (stored a).scalar.real_reference u 0 = (scalar a).real_reference u 0 := by
        rw [(hscalar_ident a).2.2.1]
      rw [href a u j, href_eq]
    have hdom_a : ∀ a, (S.family.test a).ordinary.domain =
        (scalar a).domain ∩ (source.family.test a).ordinary.domain := fun a => by
      have hdom_scalar : (stored a).scalar.domain = (scalar a).domain := (hscalar_ident a).1.symm
      have hdom_source : ((V₀.state (stored a).old).family.test ()).ordinary.domain =
          (source.family.test a).ordinary.domain := by
        rw [hold a, packetTest_ordinary_domain_of_requestEq (source.request a) (source.tests a)]
      rw [hdom a, hdom_scalar, hdom_source]
    have hproj_a : ∀ a z, passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0)) =
          (source.family.test a).ordinary.value z := fun a z => by
      have hval_eq : profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0) =
          (S.family.test a).ordinary.value z := (hval_a a z).symm
      rw [hval_eq, hproj a z, hold a,
        packetTest_ordinary_value_of_requestEq (source.request a) (source.tests a) z]
    exact ⟨scalar, hscalar_ident, hscalar_controls, hscalar_room, hval_a, href_a, hdom_a, hproj_a⟩
  exact ⟨R₀, W, source, stored, K, hR, hrefines, himage, hcert, hstored, hold,
    hK_nonneg, htarget_bound, hanchors, hslack, hscalars⟩

end Hilbert16.OrdinaryPacketPackages
