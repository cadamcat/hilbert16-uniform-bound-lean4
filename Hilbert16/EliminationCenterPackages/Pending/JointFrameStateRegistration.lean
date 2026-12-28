import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.AvailabilityIngredients
/-! # Complete registration of native joint frame states

The selected availability contains exactly the planned chart states ready
for every member. Native anchor families register their actual evaluations
and bounds, retaining the whole state rather than only its tests and lifts.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–158;
11-counting.tex:838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.EliminationCenterPackages

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Registration in the native availability is equivalent to the complete
joint source-state condition. Source: 03-separation.tex:78–112. -/
def JointFrameStateRegistration (X : FrameDispersal E) (D : PacketData X.core) : Prop :=
  ∀ s : PacketPathState X.core,
    (∃ h : D.availability.History, D.availability.state h = s) ↔ JointGood X s

private theorem suppliedTest_transport
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T U) {lift lift' : Bool → Fin m → FlagLift F}
    (hLift : lift' = lift) (h : SuppliedTest E T lift) : SuppliedTest E U lift' := by
  subst R'
  cases eq_of_heq hT
  rw [hLift]
  exact h

/-- Produce the native constrained family, then register the exact member
states built from that family's own evaluations and differentiated bounds.
Source: 03-separation.tex:78–112,1335–1374; 04-calculus.tex:46–77,93–158. -/
theorem jointFrame_registeredAnchorFamilies
    (X : FrameDispersal E) (D : PacketData X.core) (plan : D.plan = X.plan)
    (registered : JointFrameStateRegistration X D)
    (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (targets : PacketTargets X.core (X.plan R).working)
    (constraints : ∀ q, OrdinaryConstraint b M
      (fun j => (targets.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests targets (X.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, ChartFrameBackgroundEvaluation E X.regular (I.evaluation q)) ∧
      ∃ bounds : DifferentiatedPacketBounds I.family I.evaluation,
        Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
        (∀ q (j : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
          (I.family.test q).path.referenceLog j u ≤ 2 * (I.family.test q).path.rate j u) ∧
        ∃ history : ℕ → D.availability.History, ∀ q,
          D.availability.state (history q) = chartMemberState I.family I.evaluation bounds q ∧
          (D.availability.state (history q)).request = (D.plan R).working ∧
          JointGood X (D.availability.state (history q)) := by
  classical
  obtain ⟨I, profile, ordinary, background, ⟨bounds⟩, geometry, forward, rate, members⟩ :=
    FrameDispersal.retainedFrame_anchorFamilies X p M R targets constraints
  have good : ∀ q, JointGood X (chartMemberState I.family I.evaluation bounds q) := by
    intro q
    obtain ⟨s, hs, hrequest, htests, hlift⟩ := members q
    have supplied : SuppliedTest E (I.family.test q) (I.evaluation q).lift :=
      suppliedTest_transport hrequest htests hlift.symm hs.1.1.1.1.2
    have rooms : ChartTestRooms E (I.family.test q) :=
      ChartDispersal.chartTestRooms_of_heq hrequest htests hs.1.2
    have ready : MemberReady X (I.family.test q) :=
      MemberReady.of_heq X hrequest htests hs.2
    exact ⟨⟨⟨⟨⟨background q, supplied⟩, I.family.free_rules q⟩, R, rfl⟩, rooms⟩, ready⟩
  choose history identity using fun q => (registered _).2 (good q)
  refine ⟨I, profile, ordinary, background, bounds, geometry, forward, rate, history, ?_⟩
  intro q
  refine ⟨identity q, ?_, ?_⟩
  · rw [identity q, plan]
    rfl
  · rw [identity q]
    exact good q

end Hilbert16.EliminationCenterPackages
