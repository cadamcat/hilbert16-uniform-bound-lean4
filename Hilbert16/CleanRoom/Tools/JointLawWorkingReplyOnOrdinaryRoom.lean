import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawExactPlanJoins
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # The measured replies on a selected smaller ordinary room -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R : PacketRequest m n k b}
  (P : PlannedPacketRequest Out R) (room : OrdinaryRoom n b)
  (small : room.smaller ⊆ P.working.ordinary.smaller) (large : room.larger ⊆ P.working.ordinary.larger)

/-- The selected smaller ordinary room retains the same numerical plan,
cut inventory, comparison expressions, and all its retained joins.
Source: 03-separation.tex:91–112,142–147,191–205. -/
def planInOrdinaryRoom : PlannedPacketRequest Out R :=
  { P with
    working := P.working.withRoom room
    refines := P.refines.trans (refines_requestWithRoom P.working.refines_refl P.working.ordinary room small large) }

/-- The original measured reply on the families which a chart carries also
serves every finite part of the same plan on the selected smaller ordinary room. The original source
functions, determinations and finite truncations are retained. -/
theorem carriedWorkingReply_inOrdinaryRoom {chart : FamilyCarrier C} (growth : PacketRequest m n k b → ℝ)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (reply : ∀ (ι : Type) (A : ControlledPacketTests F b P.working ι), A.InAngularRooms → chart.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ O : FlagPacketResponse A seed, PlannedCuts P O ∧ O.KeepsJoins ∧
          (∀ L, L.Refines P.working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O)
    (ι : Type) (A : ControlledPacketTests F b (planInOrdinaryRoom P room small large).working ι)
    (angular : A.InAngularRooms) (carried : chart.Carries A) (seed : ∀ i, PacketFlagEvaluation Out (A.test i)) :
    ∃ O : FlagPacketResponse A seed, PlannedCuts (planInOrdinaryRoom P room small large) O ∧ O.KeepsJoins ∧
      (∀ L, L.Refines (planInOrdinaryRoom P room small large).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
      ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O := by
  let range : PacketFamilyOrdinaryRange A P.working.ordinary :=
    PacketFamilyOrdinaryRange.of_box_subset A P.working.ordinary large
  let B : ControlledPacketTests F b P.working ι := packetFamilyOnOrdinaryRoomWithJoins A P.working.ordinary P.working.retainedJoins range
  let flags : ∀ i, PacketFlagEvaluation Out (B.test i) := fun i =>
    flagOnOrdinaryRoomWithJoins A P.working.ordinary P.working.retainedJoins range i (seed i)
  obtain ⟨answer, cuts, keeps, grows, ⟨H, far, targets, losses⟩⟩ :=
    reply ι B angular ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ flags
  let fitRange : PacketFamilyOrdinaryRange B room := familyOwnRoomRange A
  let transported : FlagPacketResponse A seed := responseOnOrdinaryRoomWithJoins fitRange P.working.retainedJoins
    (fun _ h => h) answer
  refine ⟨transported, cuts, ⟨fun i j => keeps.1 i j, fun i sign j u hf hA => keeps.2 i sign j u hf hA⟩, ?_, H, far,
    responseOnOrdinaryRoomWithJoins_forward fitRange P.working.retainedJoins (fun _ h => h) answer targets losses⟩
  intro L held
  let original := L.withRoom P.working.ordinary
  have supported : original.Refines P.working := held.onOrdinaryRoom P.working.ordinary
  have same : original.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have measured := PacketLabelGrowth.of_sameShape same.symm ((shape original L same) ▸ grows original supported)
  exact labelGrowthOnOrdinaryRoomWithJoins (fitRange.on_response answer) P.working.retainedJoins measured

#print axioms planInOrdinaryRoom
#print axioms carriedWorkingReply_inOrdinaryRoom

end Hilbert16.CleanRoom.JointGrowth
