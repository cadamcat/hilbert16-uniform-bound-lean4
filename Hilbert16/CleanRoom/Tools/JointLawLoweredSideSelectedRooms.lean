import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Lower-power side rooms on the whole selected family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}

/-- Fit common inward sides on every selected native test after one
delay. The exact original family supplies comparison names, angular
determinations and sample lifts. This restriction prepares tested
rooms for a reply on the same histories.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,191–205,1335–1392;
04-calculus.tex:34–77,95–158. -/
theorem selectedFamily_onLoweredSideRooms_after_common_delay
    (S : SelectedHistoryFamily V rate R) (_ : RateGapOrdinaryGrowth S.family)
    {w c K : ℝ} (raises : ∀ i, (S.family.test i).geometry.sideWeight ≤ w)
    (constant : 2 * S.family.commonBound ≤ c) (wide : 512 ≤ c) (clearance : 96 * Real.exp 1 ≤ c)
    (low : 2 ≤ K) (decrease : ∀ i, K ≤ (S.family.test i).geometry.sidePower) (minimumBuffer : ℕ) :
    ∃ (power : ℕ) (delay : ℝ) (B : ControlledPacketTests F b R ℕ) (E : ∀ i, PacketFlagEvaluation C (B.test i)),
      minimumBuffer ≤ power ∧ 1 ≤ delay ∧ B.InAngularRooms ∧
      (∀ i, (B.test i).geometry.sideWeight = w ∧ (B.test i).geometry.sidePower = K) ∧ RoomComparisonReadback S.family B ∧
      (∀ i sign j u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).sideWidth u = 1 / (c * (B.test i).path.rate j u *
          (1 + (B.test i).path.referenceLog j u) ^ power) ∧
        ((B.test i).geometry.room sign j).collarWidth u = (B.test i).geometry.epsilon j / (c * ((B.test i).path.rate j u) ^ 2)) ∧
      (∀ i, SamePacketPath (S.family.test i) (B.test i) ∧
        (B.test i).workingAnchor = (S.family.test i).workingAnchor + delay ∧
        (B.test i).geometry.commonStart = (S.family.test i).geometry.commonStart + delay ∧
        (E i).lift = (S.evaluation i).lift ∧ (B.test i).geometry.epsilon = (S.family.test i).geometry.epsilon ∧
        ∀ sign j u, (B.test i).geometry.commonStart < u →
          ((B.test i).geometry.room sign j).good u = ((S.family.test i).geometry.room sign j).good u) ∧
      ∀ N, OrdinaryTaylorControl S.family N → Nonempty (OrdinaryTaylorControl B N) := by
  obtain ⟨power, delay, B, E, enough, positive, rooms, parameters, readback, widths, kept, _, taylor⟩ :=
    loweredSideRooms_after_common_delay S.family S.forward (fun i => (S.evaluation i).flag) S.controls.epsilon_positive
      S.controls.epsilon_fixed raises constant wide clearance low le_rfl (fun i => (add_zero K).trans_le (decrease i))
      minimumBuffer
  refine ⟨power, delay, B, E, enough, positive, rooms, parameters, readback, widths, fun i => ⟨?_, (kept i).2.2⟩, taylor⟩
  unfold SamePacketPath
  rw [(kept i).1, (kept i).2.1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms selectedFamily_onLoweredSideRooms_after_common_delay

end Hilbert16.CleanRoom.JointGrowth
