import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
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
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ExactRestrictedTailState
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.OrdinaryOrder
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RestrictedHistoryFamily
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScalarControlRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScalarSlowJets
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def castPassiveProfileTailState
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {r : Space q}
    {S₁ S₂ : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (h : S₁ = S₂) (T : PassiveProfileTailState P q r S₁ R target scalar) :
    PassiveProfileTailState P q r S₂ R target scalar := by
  cases h
  exact T

private theorem castPassiveProfileTailState_toState
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {r : Space q}
    {S₁ S₂ : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (h : S₁ = S₂) (T : PassiveProfileTailState P q r S₁ R target scalar) :
    (castPassiveProfileTailState h T).toState = T.toState := by
  cases h
  rfl

private theorem castPassiveProfileTailState_cut
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {r : Space q}
    {S₁ S₂ : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (h : S₁ = S₂) (T : PassiveProfileTailState P q r S₁ R target scalar) :
    (castPassiveProfileTailState h T).cut = T.cut := by
  cases h
  rfl

private theorem castPassiveProfileTailState_anchor
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {r : Space q}
    {S₁ S₂ : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (h : S₁ = S₂) (T : PassiveProfileTailState P q r S₁ R target scalar) :
    (castPassiveProfileTailState h T).anchor = T.anchor := by
  cases h
  rfl

/-- A profile lift over an exact source family retains the full controlled
singleton family and evaluation at every member.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:46–77,93–127. -/
/- Repack each scalar at R.jetOrder with the same five field identities and
all-order controls, as in the existing restricted history constructor.
Use source.Exact a to expose the actual singleton source state and its bounds.
Apply the exact restricted-tail constructor with that same source member,
Q and L, then transport the tail along the source state equality.
Package the actual tails as histories and rewrite using the supplied state map. -/
theorem passiveExactRestrictedProfileHistoryFamily_exists
    {Tag : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) (rateConstant : ℝ)
    (source : SelectedHistoryFamily V₀ rateConstant W)
    (source_exact : source.Exact)
    (cut anchor : ℕ → ℝ)
    (cut_ge : ∀ a, (source.family.test a).geometry.commonStart ≤ cut a)
    (anchor_ge : ∀ a, (source.family.test a).workingAnchor ≤ anchor a)
    (backstep : ∀ a, cut a = anchor a - W.backstep)
    (Q : PacketFamilyStartRestriction source.family source.evaluation source.bounds cut anchor)
    (L : PassiveFamilyLift r Q.controlled.family R)
    (target : ℕ → Space (n + q))
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    {forward : ℕ → ℝ} (controls : ScalarForwardRealControls scalar forward)
    (lift_anchor : ∀ a, (L.lift a).anchor = anchor a)
    (value : ∀ a z, (L.lift a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0))
    (reference : ∀ a u j, (L.lift a).ordinary.real_reference u j =
      Fin.append b r j + (scalar a).real_reference u 0 * (target a j - Fin.append b r j))
    (domain : ∀ a, (L.lift a).ordinary.domain =
      (scalar a).domain ∩ (source.family.test a).ordinary.domain) :
    ∃ stored : ℕ → PassiveProfileHistory P q r V₀,
      (∀ a, (stored a).old = source.history a ∧ (stored a).request = R ∧
        (stored a).target = target a ∧
        (stored a).scalar.domain = (scalar a).domain ∧
        (stored a).scalar.value = (scalar a).value ∧
        (stored a).scalar.real_reference = (scalar a).real_reference ∧
        (stored a).scalar.start = (scalar a).start ∧
        (stored a).scalar.halfWidth = (scalar a).halfWidth ∧
        (stored a).tail.cut = cut a ∧ (stored a).tail.anchor = anchor a) ∧
      ∀ a, ∃ bounds : DifferentiatedPacketBounds
          (L.family.reindex (fun _ : Unit => a)) (fun _ => L.evaluation Q.evaluation a),
        V.state (e (.profile (stored a))) =
          { request := passiveWorkingRequest r R W,
            family := L.family.reindex (fun _ : Unit => a),
            evaluation := fun _ => L.evaluation Q.evaluation a, bounds := bounds } := by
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
      (repack a).domain ∩ (source.family.test a).ordinary.domain := by
    intro a
    rw [(hrepack a).1]
    exact domain a
  have specT : ∀ a, ∃ T : PassiveProfileTailState P q r (V₀.state (source.history a)) R
      (target a) (repack a),
      T.cut = cut a ∧ T.anchor = anchor a ∧
      ∃ bounds : DifferentiatedPacketBounds (L.family.reindex (fun _ : Unit => a))
          (fun _ => L.evaluation Q.evaluation a),
        T.toState =
          { request := passiveWorkingRequest r R W,
            family := L.family.reindex (fun _ : Unit => a),
            evaluation := fun _ => L.evaluation Q.evaluation a, bounds := bounds } := by
    intro a
    obtain ⟨memberBounds, hstate_old⟩ := source_exact a
    obtain ⟨T_raw, hcut, hanchor, bounds, htoState⟩ :=
      passiveExactRestrictedProfileTailState_exists P r R W hW source.family source.evaluation
        source.bounds a memberBounds cut anchor cut_ge anchor_ge backstep Q (target a)
        (repack a) L (lift_anchor a) (hvalue a) (hreference a) (hdomain a) restriction
    let T := castPassiveProfileTailState hstate_old.symm T_raw
    refine ⟨T, ?_, ?_, bounds, ?_⟩
    · rw [castPassiveProfileTailState_cut hstate_old.symm T_raw]
      exact hcut
    · rw [castPassiveProfileTailState_anchor hstate_old.symm T_raw]
      exact hanchor
    · rw [castPassiveProfileTailState_toState hstate_old.symm T_raw]
      exact htoState
  let tailOf : ∀ a, PassiveProfileTailState P q r (V₀.state (source.history a)) R
      (target a) (repack a) :=
    fun a => Classical.choose (specT a)
  let stored : ℕ → PassiveProfileHistory P q r V₀ := fun a => {
    old := source.history a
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
    obtain ⟨bounds, htoState⟩ := hTa.2.2
    exact ⟨bounds, htoState⟩

end Hilbert16.OrdinaryPacketPackages
