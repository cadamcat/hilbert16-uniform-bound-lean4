import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Keep the supplied transport and anchor synchronization as the first conjunct.
Use the exact history equation to identify each guarded profile with stored a.
At each fixed order choose the supplied common scalar constant and modulus.
Transfer jets and Taylor comparisons through domain, value and reference.
Use target_bound directly and transfer the strip through domain and width.
Transfer the derivative through value; room starts give scalar membership. -/
/-- Common scalar controls give the retained-profile certificate on a
supplied synchronized family with exactly those scalar data.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,746–784. -/
theorem passiveProfile_controlledCertificate_of_scalarFamily
    {Tag : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    (history : ∀ a, e.symm (S.history a) = .profile (stored a))
    (certified : PassiveStoredCertified P q r V₀ V e U₀ R S)
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (controls : ScalarForwardRealControls scalar (fun a => (S.family.test a).geometry.commonStart))
    (domain : ∀ a, (stored a).scalar.domain = (scalar a).domain)
    (value : ∀ a, (stored a).scalar.value = (scalar a).value)
    (reference : ∀ a, (stored a).scalar.real_reference = (scalar a).real_reference)
    (width : ∀ a, (stored a).scalar.halfWidth = (scalar a).halfWidth)
    (K : ℝ) (hK : 0 ≤ K)
    (target_bound : ∀ a, ‖(stored a).target - Fin.append b r‖ ≤ K)
    (room : ScalarInitialRoomControls scalar
      (fun a sign j => ((S.family.test a).geometry.room sign j).domain)
      (fun a => (S.family.test a).geometry.commonStart)) :
    PassiveStoredControlledCertified P q r V₀ V e U₀ R S := by
  obtain ⟨strip, D, hD⟩ := room
  have ident : ∀ a (h : PassiveProfileHistory P q r V₀),
      e.symm (S.history a) = .profile h → h = stored a := by
    intro a h hh
    exact PassiveStoredHistory.profile.inj (hh.symm.trans (history a))
  refine ⟨certified, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    refine Nonempty.elim (controls M) ?_
    intro control
    refine ⟨control.constant, control.smallJets, control.constant_positive, ?_, ?_⟩
    · intro a h hh j hj u hu hf
      have hs : h = stored a := ident a h hh
      subst hs
      rw [domain a] at hu
      rw [reference a]
      exact control.real_jet_bound a j hj u hu hf
    · intro a h hh j hjpos hj u hu hf
      have hs : h = stored a := ident a h hh
      subst hs
      rw [domain a] at hu
      rw [reference a]
      exact control.positive_jet_small a j hjpos hj u hu hf
  · exact ⟨K, hK, fun a h hh => by
      have hs : h = stored a := ident a h hh
      subst hs
      exact target_bound a⟩
  · intro M
    refine Nonempty.elim (controls M) ?_
    intro control
    refine ⟨control.constant, control.constant_positive, ?_⟩
    intro a h hh u v hz hf
    have hs : h = stored a := ident a h hh
    subst hs
    rw [domain a] at hz
    rw [value a, reference a]
    exact control.comparison a u v hz hf
  · intro a h hh sign band z hz
    have hs : h = stored a := ident a h hh
    subst hs
    have hstart : ((S.family.test a).geometry.room sign band).start < z.re := hz.1
    rw [(S.family.test a).geometry.common_start sign band] at hstart
    have him : |z.im| < (scalar a).halfWidth := strip.room_width a sign band z hz
    have hzdom : z ∈ (scalar a).domain := strip.forward_strip a z hstart him
    rw [domain a]
    exact hzdom
  · constructor
    · intro a h hh
      have hs : h = stored a := ident a h hh
      subst hs
      refine ⟨?_, ?_⟩
      · intro _ z hzre him
        rw [width a] at him
        have hzdom : z ∈ (scalar a).domain := strip.forward_strip a z hzre him
        rw [domain a]
        exact hzdom
      · intro _ sign j z hz
        rw [width a]
        exact strip.room_width a sign j z hz
    · refine ⟨D, ?_⟩
      intro a h hh sign j z hz
      have hs : h = stored a := ident a h hh
      subst hs
      rw [value a]
      exact hD a sign j z hz

end Hilbert16.OrdinaryPacketPackages
