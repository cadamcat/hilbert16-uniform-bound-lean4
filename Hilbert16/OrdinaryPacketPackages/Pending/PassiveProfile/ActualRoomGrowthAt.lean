import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomLabelGrowth
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private theorem packetLabelGrowth_congr
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R' : PacketRequest m n k b} {ι : Type}
    {A₁ A₂ : ControlledPacketTests F b R' ι}
    {E₁ : ∀ i, PacketEvaluation C (A₁.test i)}
    {E₂ : ∀ i, PacketEvaluation C (A₂.test i)}
    (hA : A₁ = A₂) (hE : HEq E₁ E₂)
    {L : PacketRequest m n k b} {K : ℝ} :
    PacketLabelGrowth A₁ E₁ L K ↔ PacketLabelGrowth A₂ E₂ L K := by
  cases hA
  cases eq_of_heq hE
  rfl

/-- An actual room copy retains growth of both the selected family and
its member states at the same requested constants.
Source: 03-separation.tex:93–103;04-calculus.tex:288–304. -/
/- For each supplied growth extension, retain the same threshold and
apply passiveActualRoom_labelGrowthAt to the family and each old state.
ImageAlong identifies each copied history's old history with the given
member; its own room witness supplies the state copy. Rewrite the exact
family/evaluation identities. The growth request and constants stay fixed. -/
theorem passiveActualRoom_growthAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (B : SelectedHistoryFamily V rateConstant R) (O : OrdinaryRoom n b)
    (values : ∀ a sign j z, z ∈ ((B.family.test a).geometry.room sign j).domain →
      (B.family.test a).ordinary.value z ∈ O.larger)
    (S : SelectedHistoryFamily (passiveActualRoomAvailability V) rateConstant (R.withRoom O))
    (family : S.family = passiveFamilyWithOrdinaryRoom B.family O values)
    (evaluation : HEq S.evaluation
      (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (B.evaluation a)))
    (image : B.ImageAlong (fun h : PassiveActualRoomHistory V => h.old) S)
    (R₀ : PacketRequest m n k b) (growthBound : PacketRequest m n k b → ℝ)
    (growth : B.GrowthAt R₀ growthBound) : S.GrowthAt R₀ growthBound := by
  intro L hL
  obtain ⟨growthB_fam, growthB_states⟩ := growth L hL
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hH, hAt⟩ := growthB_fam
    have hAt_copy := passiveActualRoom_labelGrowthAt B.family B.evaluation O values L H (growthBound L) hAt
    have hgrowth_copy : PacketLabelGrowth (passiveFamilyWithOrdinaryRoom B.family O values)
        (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (B.evaluation a)) L (growthBound L) :=
      ⟨H, hH, hAt_copy⟩
    exact (packetLabelGrowth_congr family evaluation).2 hgrowth_copy
  · intro q
    have hold : (S.history q).old = B.history q := image.1 q
    have hgrowth_q := growthB_states q
    rw [← hold] at hgrowth_q
    obtain ⟨H, hH, hAt⟩ := hgrowth_q
    have hAt_copy := passiveActualRoom_labelGrowthAt ((V.state (S.history q).old).family)
      ((V.state (S.history q).old).evaluation) (S.history q).ordinary (S.history q).values L H (growthBound L) hAt
    exact ⟨H, hH, hAt_copy⟩

end Hilbert16.OrdinaryPacketPackages
