import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Histories
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.TailStates
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredStateAnchor
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem packetTest_workingAnchor_of_requestEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (requestEq : R = R')
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : HEq T T') :
    T.workingAnchor = T'.workingAnchor := by
  subst requestEq
  cases eq_of_heq h
  rfl

/-- The actual state of a stored history carries the tail's prescribed anchor. -/
private theorem passiveStored_state_workingAnchor
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {V₀ : PacketAvailability P.core P.data.plan}
    (h : PassiveStoredHistory P q r V₀) :
    (h.state.family.test ()).workingAnchor = h.anchor := by
  cases h with
  | rational h =>
    change (h.tail.lift.lift ()).anchor = h.tail.anchor
    exact h.tail.lift_anchor ()
  | profile h =>
    change (h.tail.lift.lift ()).anchor = h.tail.anchor
    exact h.tail.lift_anchor ()

/-- A synchronized stored certificate identifies the working anchors of the
actual passive family and any supplied source family along its history map.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
/- Use request equality to eliminate the dependent HEq in S.tests.
Rewrite the actual state by state at e.symm (S.history a), then read its
stored anchor with passiveStoredHistory_state_anchor. The certificate's
synchronization and image's member equality identify the old singleton.
Use S₀.request and S₀.tests to read that singleton's working anchor. -/
theorem passiveStoredCertified_anchors_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R)
    (W : PacketRequest m n k b)
    (S₀ : SelectedHistoryFamily V₀ U₀.rateConstant W)
    (certified : PassiveStoredCertified P q r V₀ V e U₀ R S)
    (image : S₀.ImageAlong (fun h => (e.symm h).old) S) :
    ∀ a, (S.family.test a).workingAnchor = (S₀.family.test a).workingAnchor := by
  intro a
  have hReq : ((V.state (S.history a)).family.test ()).workingAnchor =
      (S.family.test a).workingAnchor :=
    packetTest_workingAnchor_of_requestEq (S.request a) (S.tests a)
  have hstate : V.state (S.history a) = (e.symm (S.history a)).state := by
    have h := state (e.symm (S.history a))
    rwa [Equiv.apply_symm_apply] at h
  have hStored : (((e.symm (S.history a)).state).family.test ()).workingAnchor =
      (e.symm (S.history a)).anchor :=
    passiveStored_state_workingAnchor (e.symm (S.history a))
  have hsync : (e.symm (S.history a)).anchor =
      ((V₀.state (e.symm (S.history a)).old).family.test ()).workingAnchor :=
    certified.2 a
  have hold : (e.symm (S.history a)).old = S₀.history a := image.1 a
  have hOld : ((V₀.state (S₀.history a)).family.test ()).workingAnchor =
      (S₀.family.test a).workingAnchor :=
    packetTest_workingAnchor_of_requestEq (S₀.request a) (S₀.tests a)
  calc (S.family.test a).workingAnchor
      = ((V.state (S.history a)).family.test ()).workingAnchor := hReq.symm
      _ = (((e.symm (S.history a)).state).family.test ()).workingAnchor := by
          rw [hstate]
      _ = (e.symm (S.history a)).anchor := hStored
      _ = ((V₀.state (e.symm (S.history a)).old).family.test ()).workingAnchor := hsync
      _ = ((V₀.state (S₀.history a)).family.test ()).workingAnchor := by rw [hold]
      _ = (S₀.family.test a).workingAnchor := hOld

end Hilbert16.OrdinaryPacketPackages
