import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ForwardHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.OrdinaryOrder
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RestrictedTailState
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RetainedTail
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScalarControlRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScalarSlowJets
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Repack each supplied scalar at the selecting request order using slow jets.
Retain its domain, global functions, start, width and all-order controls.
Apply the accepted restricted tail to each exact old state at cut and anchor,
using the same supplied Q, L and current-room scalar derivative bound.
Package these tails as profile histories and read their exact test and lift.
Transport each old growth witness through the retained tail at the same K. -/
/-- A supplied restricted profile lift is realized over its exact old histories
at the prescribed starts and anchors, without choosing new target data.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–127,288–304,746–784. -/
theorem passiveRestrictedProfileHistoryFamily_exists
    {Tag : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W)
    (A : ControlledPacketTests F b W ℕ)
    (cut anchor : ℕ → ℝ)
    (cut_ge : ∀ a, (A.test a).geometry.commonStart ≤ cut a)
    (anchor_ge : ∀ a, (A.test a).workingAnchor ≤ anchor a)
    (backstep : ∀ a, cut a = anchor a - W.backstep)
    (Q : ControlledPacketStartRestriction A cut anchor)
    (L : PassiveFamilyLift r Q.family R)
    (target : ℕ → Space (n + q))
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    {forward : ℕ → ℝ} (controls : ScalarForwardRealControls scalar forward)
    (lift_anchor : ∀ a, (L.lift a).anchor = anchor a)
    (value : ∀ a z, (L.lift a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0))
    (reference : ∀ a u j, (L.lift a).ordinary.real_reference u j =
      Fin.append b r j + (scalar a).real_reference u 0 * (target a j - Fin.append b r j))
    (domain : ∀ a, (L.lift a).ordinary.domain =
      (scalar a).domain ∩ (A.test a).ordinary.domain)
    (scalar_deriv : ∃ D : ℝ, ∀ a sign j z,
      z ∈ ((Q.family.test a).geometry.room sign j).domain →
        ‖deriv (scalar a).value z‖ ≤ D)
    (history : ℕ → V₀.History)
    (requested : ∀ a, (V₀.state (history a)).request = W)
    (tests : ∀ a, HEq ((V₀.state (history a)).family.test ()) (A.test a))
    (K : PacketRequest m n k b → ℝ)
    (growth : ∀ a (Q : PacketRequest m (n + q) k (Fin.append b r)), Q.GrowthExtension R →
      PacketLabelGrowth (V₀.state (history a)).family (V₀.state (history a)).evaluation
        (passivePushRequest r Q) (K (passivePushRequest r Q))) :
    ∃ stored : ℕ → PassiveProfileHistory P q r V₀,
      (∀ a, (stored a).old = history a ∧ (stored a).request = R ∧
        (stored a).target = target a ∧
        (stored a).scalar.domain = (scalar a).domain ∧
        (stored a).scalar.value = (scalar a).value ∧
        (stored a).scalar.real_reference = (scalar a).real_reference ∧
        (stored a).scalar.start = (scalar a).start ∧
        (stored a).scalar.halfWidth = (scalar a).halfWidth ∧
        (stored a).tail.cut = cut a ∧ (stored a).tail.anchor = anchor a) ∧
      ∀ a,
        (V.state (e (.profile (stored a)))).request = passiveWorkingRequest r R W ∧
        HEq ((V.state (e (.profile (stored a)))).family.test ()) (L.family.test a) ∧
        ((V.state (e (.profile (stored a)))).evaluation ()).lift = ((V₀.state (history a)).evaluation ()).lift ∧
        ∀ Q : PacketRequest m (n + q) k (Fin.append b r), Q.GrowthExtension R →
          PacketLabelGrowth (V.state (e (.profile (stored a)))).family
            (V.state (e (.profile (stored a)))).evaluation Q
            (K (passivePushRequest r Q)) := by
  classical
  have hslow := scalarForwardRealControls_slow_jets scalar controls
  have spec : ∀ a, ∃ O' : OrdinaryTest 1 (0 : Space 1) R.jetOrder,
      O'.domain = (scalar a).domain ∧ O'.value = (scalar a).value ∧
      O'.real_reference = (scalar a).real_reference ∧ O'.start = (scalar a).start ∧
      O'.halfWidth = (scalar a).halfWidth :=
    fun a => ordinaryTest_at_order_exists (scalar a) R.jetOrder
      (fun j k hk _hkM => hslow a j k hk)
  let repack : ℕ → OrdinaryTest 1 (0 : Space 1) R.jetOrder :=
    fun a => Classical.choose (spec a)
  have hrepack : ∀ a,
      (repack a).domain = (scalar a).domain ∧ (repack a).value = (scalar a).value ∧
      (repack a).real_reference = (scalar a).real_reference ∧
      (repack a).start = (scalar a).start ∧
      (repack a).halfWidth = (scalar a).halfWidth :=
    fun a => Classical.choose_spec (spec a)
  have hsingle : ∀ a, ScalarForwardRealControls (fun _ : Unit => scalar a) (fun _ => forward a) := by
    intro a M
    exact Nonempty.elim (controls M) fun control => ⟨{
      constant := control.constant
      constant_positive := control.constant_positive
      smallJets := control.smallJets
      real_jet_bound := fun _ order hle u hu => control.real_jet_bound a order hle u hu
      positive_jet_small := fun _ order hpos hle u hu =>
        control.positive_jet_small a order hpos hle u hu
      comparison := fun _ u v hz => control.comparison a u v hz
    }⟩
  have hcontrols : ∀ a, ScalarForwardRealControls (fun _ : Unit => repack a) (fun _ => forward a) := by
    intro a
    refine scalarForwardRealControls_restrict (fun _ => scalar a) (fun _ => repack a)
      (hsingle a) (fun _ => (hrepack a).2.1) (fun _ => (hrepack a).2.2.1) ?_
    intro _ z hz
    rw [(hrepack a).1] at hz
    exact hz
  obtain ⟨D, hD⟩ := scalar_deriv
  have hvalue : ∀ a z, (L.lift a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (target a) ((repack a).value z 0) := by
    intro a z
    rw [(hrepack a).2.1]
    exact value a z
  have hreference : ∀ a u j, (L.lift a).ordinary.real_reference u j =
      Fin.append b r j +
        (repack a).real_reference u 0 * (target a j - Fin.append b r j) := by
    intro a u j
    rw [(hrepack a).2.2.1]
    exact reference a u j
  have hdomain : ∀ a, (L.lift a).ordinary.domain =
      (repack a).domain ∩ (A.test a).ordinary.domain := by
    intro a
    rw [(hrepack a).1]
    exact domain a
  have hderiv : ∀ a, ∃ D : ℝ, ∀ sign j z,
      z ∈ ((Q.family.test a).geometry.room sign j).domain →
        ‖deriv (repack a).value z‖ ≤ D := by
    intro a
    refine ⟨D, ?_⟩
    intro sign j z hz
    rw [(hrepack a).2.1]
    exact hD a sign j z hz
  have specT : ∀ a, ∃ T : PassiveProfileTailState P q r (V₀.state (history a)) R
      (target a) (repack a),
      T.cut = cut a ∧ T.anchor = anchor a ∧
      HEq (T.toState.family.test ()) (L.family.test a) ∧
      (T.toState.evaluation ()).lift = ((V₀.state (history a)).evaluation ()).lift :=
    fun a => passiveRestrictedProfileTailState_exists P r R W hW A a
      (V₀.state (history a)) (requested a) (tests a) cut anchor cut_ge anchor_ge
      backstep Q (target a) (repack a) L (lift_anchor a) (hvalue a) (hreference a)
      (hdomain a) (hderiv a) restriction
  let tailOf : ∀ a, PassiveProfileTailState P q r (V₀.state (history a)) R
      (target a) (repack a) :=
    fun a => Classical.choose (specT a)
  let stored : ℕ → PassiveProfileHistory P q r V₀ := fun a => {
    old := history a
    request := R
    target := target a
    scalar := repack a
    scalar_controls := ⟨_, hcontrols a⟩
    tail := tailOf a
  }
  refine ⟨stored, ?_, ?_⟩
  · intro a
    have hTa := Classical.choose_spec (specT a)
    exact ⟨rfl, rfl, rfl, (hrepack a).1, (hrepack a).2.1, (hrepack a).2.2.1,
      (hrepack a).2.2.2.1, (hrepack a).2.2.2.2, hTa.1, hTa.2.1⟩
  · intro a
    have hTa := Classical.choose_spec (specT a)
    have hstate : V.state (e (.profile (stored a))) = (tailOf a).toState := by
      simpa [PassiveStoredHistory.state, PassiveProfileHistory.state, stored] using
        state (.profile (stored a))
    rw [hstate]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change passiveWorkingRequest r R (V₀.state (history a)).request =
        passiveWorkingRequest r R W
      exact congr_arg (passiveWorkingRequest r R) (requested a)
    · exact hTa.2.2.1
    · exact hTa.2.2.2
    · intro Q hQ
      rcases passiveProfileTailState_retained (tailOf a) with ⟨_, _, _, _, _, _, hgrowth⟩
      exact hgrowth Q (K (passivePushRequest r Q)) (growth a Q hQ)

end Hilbert16.OrdinaryPacketPackages
