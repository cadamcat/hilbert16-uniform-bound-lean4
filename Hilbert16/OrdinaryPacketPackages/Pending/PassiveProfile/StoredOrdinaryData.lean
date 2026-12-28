import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The actual selected profile histories determine the whole ordinary
functions, real references, domains and original-coordinate projections.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:40–77,725–729,746–784. -/
/- Eliminate S.request and S.tests to transport ordinary fields from its state.
Rewrite that state using the supplied availability equation and member map.
Read value, reference and domain from the actual stored profile tail.
Use the tail lift's value_eq and restriction.tests.ordinary to read the old
ordinary projection globally. No current domain membership is required for
function identities; do not identify starts or half-widths of lifted tests. -/
theorem passiveStoredProfileFamily_ordinaryData
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (rateConstant : ℝ)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V rateConstant R)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    (members : ∀ a, e.symm (S.history a) = .profile (stored a)) :
    (∀ a z, (S.family.test a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (stored a).target ((stored a).scalar.value z 0)) ∧
    (∀ a u j, (S.family.test a).ordinary.real_reference u j =
      Fin.append b r j + (stored a).scalar.real_reference u 0 *
        ((stored a).target j - Fin.append b r j)) ∧
    (∀ a, (S.family.test a).ordinary.domain = (stored a).scalar.domain ∩
      ((V₀.state (stored a).old).family.test ()).ordinary.domain) ∧
    (∀ a z, passiveOrdinaryProjection (𝕜 := ℂ) n q ((S.family.test a).ordinary.value z) =
      ((V₀.state (stored a).old).family.test ()).ordinary.value z) := by
  have h_val : ∀ {req₁ req₂ : PacketRequest m (n + q) k (Fin.append b r)} (hreq : req₁ = req₂)
      {t₁ : PacketTest F (n + q) (Fin.append b r) req₁} {t₂ : PacketTest F (n + q) (Fin.append b r) req₂}
      (h : HEq t₁ t₂) (z : ℂ),
      t₁.ordinary.value z = t₂.ordinary.value z := by
    intro req₁ req₂ hreq t₁ t₂ h z
    cases hreq
    have heq : t₁ = t₂ := eq_of_heq h
    rw [heq]
  have h_ref : ∀ {req₁ req₂ : PacketRequest m (n + q) k (Fin.append b r)} (hreq : req₁ = req₂)
      {t₁ : PacketTest F (n + q) (Fin.append b r) req₁} {t₂ : PacketTest F (n + q) (Fin.append b r) req₂}
      (h : HEq t₁ t₂) (u : ℝ) (j : Fin (n + q)),
      t₁.ordinary.real_reference u j = t₂.ordinary.real_reference u j := by
    intro req₁ req₂ hreq t₁ t₂ h u j
    cases hreq
    have heq : t₁ = t₂ := eq_of_heq h
    rw [heq]
  have h_dom : ∀ {req₁ req₂ : PacketRequest m (n + q) k (Fin.append b r)} (hreq : req₁ = req₂)
      {t₁ : PacketTest F (n + q) (Fin.append b r) req₁} {t₂ : PacketTest F (n + q) (Fin.append b r) req₂}
      (h : HEq t₁ t₂),
      t₁.ordinary.domain = t₂.ordinary.domain := by
    intro req₁ req₂ hreq t₁ t₂ h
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
  have h_ord_val (a : ℕ) (z : ℂ) :
      ((V.state (S.history a)).family.test ()).ordinary.value z =
      ((stored a).tail.lift.lift ()).ordinary.value z := by
    rw [h_state a]
    rfl
  have h_ord_ref (a : ℕ) (u : ℝ) (j : Fin (n + q)) :
      ((V.state (S.history a)).family.test ()).ordinary.real_reference u j =
      ((stored a).tail.lift.lift ()).ordinary.real_reference u j := by
    rw [h_state a]
    rfl
  have h_ord_dom (a : ℕ) :
      ((V.state (S.history a)).family.test ()).ordinary.domain =
      ((stored a).tail.lift.lift ()).ordinary.domain := by
    rw [h_state a]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z
    have hv := h_val (S.request a) (S.tests a) z
    rw [← hv, h_ord_val a z, (stored a).tail.value z]
  · intro a u j
    have hr := h_ref (S.request a) (S.tests a) u j
    rw [← hr, h_ord_ref a u j, (stored a).tail.reference u j]
  · intro a
    have hd := h_dom (S.request a) (S.tests a)
    rw [← hd, h_ord_dom a, (stored a).tail.domain]
  · intro a z
    have hv := h_val (S.request a) (S.tests a) z
    rw [← hv, h_ord_val a z, ((stored a).tail.lift.lift ()).value_eq z]
    exact congr_arg (·.value z) ((stored a).tail.restriction.controlled.tests ()).ordinary

end Hilbert16.OrdinaryPacketPackages
