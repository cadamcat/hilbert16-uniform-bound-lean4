import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.EliminationCenterPackages.Pending.JointFrameStateRegistration
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
/-! # Chart tests at prescribed anchors of the registered datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply Hilbert16.EliminationCenterPackages

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {core : PacketCore (FlagLift F) F n b}

/-- The native controlled family through the prescribed targets retains
its chart rooms and full path contexts in the very same availability.
Its evaluations and differentiated bounds determine the stored states.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:46–77,93–158. -/
theorem chart_anchors_of_registered_data (regular : FlagChartRegular E)
    (D : PacketData core) {β : Type} {member : β → PacketCore (FlagLift F) F n b}
    (receipt : JointFrameRegisteredData E D β member)
    (R : PacketRequest m n k b) (targets : PacketTargets core (D.plan R).working) :
    ∃ I : IndependentAnchorTests targets (D.plan R).comparisons,
      ∃ bounds : DifferentiatedPacketBounds I.family I.evaluation,
        Nonempty (OrdinaryAnchorProfileData I) ∧
        Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
        (∀ q, ChartTestRooms E (I.family.test q)) ∧
        (∀ q, ChartFrameBackgroundEvaluation E regular (I.evaluation q)) ∧
        (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
        ∃ history : ℕ → D.availability.History, ∀ q,
          D.availability.state (history q) = chartMemberState I.family I.evaluation bounds q := by
  obtain ⟨J, native, sameCore, sameData, plan, _, _, registered⟩ := receipt
  subst core
  have data : native = D := eq_of_heq sameData
  subst D
  have working := congrArg (fun plan => (plan R).working) plan
  have comparisons := congrArg (fun plan => (plan R).comparisons) plan
  revert targets
  rw [working, comparisons]
  intro targets
  obtain ⟨I, profile, _, background, bounds, geometry, forward, _, history, states⟩ :=
    jointFrame_registeredAnchorFamilies J native plan registered 0 (fun e => Fin.elim0 e)
      R targets (fun _ e => Fin.elim0 e)
  have good (q : ℕ) : JointGood J (chartMemberState I.family I.evaluation bounds q) := by
    rw [← (states q).1]
    exact (states q).2.2
  exact ⟨I, bounds, profile, geometry, forward, (fun q => (good q).1.2),
    background, (fun q => (good q).1.1.1.1.2), history, fun q => (states q).1⟩

#print axioms chart_anchors_of_registered_data

end Hilbert16.InversePackets.DatumEstimates
