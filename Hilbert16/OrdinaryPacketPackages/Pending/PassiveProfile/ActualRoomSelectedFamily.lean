import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomBounds
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private theorem state_test_values_of_request_and_tests
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {R : PacketRequest m n k b}
    (h : V.History) (T : PacketTest F n b R)
    (hreq : (V.state h).request = R)
    (htest : HEq ((V.state h).family.test ()) T)
    (O : OrdinaryRoom n b)
    (hval : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ O.larger) :
    ∀ u sign j z, z ∈ (((V.state h).family.test u).geometry.room sign j).domain →
      ((V.state h).family.test u).ordinary.value z ∈ O.larger := by
  intro u sign j z hz
  cases u
  subst hreq
  have hT : (V.state h).family.test () = T := eq_of_heq htest
  rw [hT] at hz ⊢
  exact hval sign j z hz

private theorem passiveTestWithOrdinaryRoom_heq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R₁ R₂ : PacketRequest m n k b} (hR : R₁ = R₂)
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} (hT : HEq T₁ T₂)
    (O : OrdinaryRoom n b)
    (v₁ : ∀ sign j z, z ∈ (T₁.geometry.room sign j).domain → T₁.ordinary.value z ∈ O.larger)
    (v₂ : ∀ sign j z, z ∈ (T₂.geometry.room sign j).domain → T₂.ordinary.value z ∈ O.larger) :
    HEq (passiveTestWithOrdinaryRoom T₁ O v₁) (passiveTestWithOrdinaryRoom T₂ O v₂) := by
  subst hR
  cases eq_of_heq hT
  rfl

private theorem packetPathState_exact_of_heq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {Q : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (s : PacketPathState Q)
    (fam : ControlledPacketTests F b R Unit)
    (ev : ∀ u, PacketEvaluation Q (fam.test u))
    (hr : s.request = R) (hf : HEq s.family fam) (he : HEq s.evaluation ev) :
    ∃ bounds : DifferentiatedPacketBounds fam ev,
      s = { request := R, family := fam, evaluation := ev, bounds := bounds } := by
  cases s
  subst hr
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq he
  exact ⟨_, rfl⟩

private theorem passiveActualRoom_family_heq_of_base
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (O : OrdinaryRoom n b)
    (values : ∀ a sign j z, z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ O.larger)
    (q : ℕ)
    (st : PacketPathState C)
    (B : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q))
    (hst : st = { request := R, family := S.family.reindex (fun _ => q),
                  evaluation := fun _ => S.evaluation q, bounds := B })
    (values_st : ∀ u sign j z, z ∈ ((st.family.test u).geometry.room sign j).domain →
      (st.family.test u).ordinary.value z ∈ O.larger) :
    HEq (passiveFamilyWithOrdinaryRoom st.family O values_st)
      ((passiveFamilyWithOrdinaryRoom S.family O values).reindex (fun _ : Unit => q)) := by
  cases hst
  rfl

private theorem passiveActualRoom_evaluation_heq_of_base
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (O : OrdinaryRoom n b)
    (values : ∀ a sign j z, z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ O.larger)
    (q : ℕ)
    (st : PacketPathState C)
    (B : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q))
    (hst : st = { request := R, family := S.family.reindex (fun _ => q),
                  evaluation := fun _ => S.evaluation q, bounds := B })
    (values_st : ∀ u sign j z, z ∈ ((st.family.test u).geometry.room sign j).domain →
      (st.family.test u).ordinary.value z ∈ O.larger) :
    HEq (fun u => passiveEvaluationWithOrdinaryRoom O (values_st u) (st.evaluation u))
      (fun _ : Unit => passiveEvaluationWithOrdinaryRoom O (values q) (S.evaluation q)) := by
  cases hst
  rfl

/-- Retain selected members after substituting their actual ordinary room.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,101–158. -/
/- Use the same family and evaluation through the room-copy constructors.
Choose each new history from its old member and the given actual room;
S.request/tests transport the supplied range to that member's singleton state.
Copy forward controls and image comparisons. If S is Exact, copy its whole
singleton state and bounds to obtain Exact for precisely those new histories. -/
theorem passiveActualRoom_selectedFamily
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (O : OrdinaryRoom n b)
    (smaller : O.smaller ⊆ R.ordinary.smaller) (larger : O.larger ⊆ R.ordinary.larger)
    (values : ∀ a sign j z, z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ O.larger) :
    ∃ S' : SelectedHistoryFamily (passiveActualRoomAvailability V) rateConstant (R.withRoom O),
      S'.family = passiveFamilyWithOrdinaryRoom S.family O values ∧
      HEq S'.evaluation (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (S.evaluation a)) ∧
      S.ImageAlong (fun h : PassiveActualRoomHistory V => h.old) S' ∧ (S.Exact → S'.Exact) := by
  let history_new : ℕ → PassiveActualRoomHistory V := fun a => {
    old := S.history a
    ordinary := O
    smaller := by
      have hR := S.request a
      rw [hR]
      exact smaller
    larger := by
      have hR := S.request a
      rw [hR]
      exact larger
    values := state_test_values_of_request_and_tests (S.history a) (S.family.test a)
      (S.request a) (S.tests a) O (values a)
  }
  let S' : SelectedHistoryFamily (passiveActualRoomAvailability V) rateConstant (R.withRoom O) := {
    family := passiveFamilyWithOrdinaryRoom S.family O values
    evaluation := fun a => passiveEvaluationWithOrdinaryRoom O (values a) (S.evaluation a)
    bounds := passiveBoundsWithOrdinaryRoom O values S.bounds
    history := history_new
    request := fun a => by
      show (V.state (S.history a)).request.withRoom O = R.withRoom O
      rw [S.request a]
    tests := fun a => passiveTestWithOrdinaryRoom_heq (S.request a) (S.tests a) O
      ((history_new a).values ()) (values a)
    lifts := fun a => S.lifts a
    forward := S.forward
    clock_split := S.clock_split
    controls := {
      start := S.controls.start
      start_bound := fun q => S.controls.start_bound q
      path_bound := fun q => S.controls.path_bound q
      polylogPower := S.controls.polylogPower
      polylog_bound := fun q => S.controls.polylog_bound q
      bufferPower := S.controls.bufferPower
      buffer_bound := fun q => S.controls.buffer_bound q
      sideWeight := S.controls.sideWeight
      side_weight_bound := fun q => S.controls.side_weight_bound q
      epsilon := S.controls.epsilon
      epsilon_positive := S.controls.epsilon_positive
      epsilon_fixed := fun q j => S.controls.epsilon_fixed q j
    }
    anchors_far := S.anchors_far
    rate := S.rate
  }
  refine ⟨S', rfl, HEq.rfl, ⟨fun q => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩, ?_⟩
  intro hExact q
  obtain ⟨B, hB⟩ := hExact q
  have hr : ((passiveActualRoomAvailability V).state (S'.history q)).request = R.withRoom O :=
    S'.request q
  have hf : HEq ((passiveActualRoomAvailability V).state (S'.history q)).family
      (S'.family.reindex (fun _ : Unit => q)) :=
    passiveActualRoom_family_heq_of_base S O values q (V.state (S.history q)) B hB
      ((history_new q).values)
  have he : HEq ((passiveActualRoomAvailability V).state (S'.history q)).evaluation
      (fun _ : Unit => S'.evaluation q) :=
    passiveActualRoom_evaluation_heq_of_base S O values q (V.state (S.history q)) B hB
      ((history_new q).values)
  exact packetPathState_exact_of_heq _ _ _ hr hf he

end Hilbert16.OrdinaryPacketPackages
