import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorGeometrySameFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamilyFreeRules
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeAimedTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeContinueFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeExactGrowth
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeForwardFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeGrowthAt
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeProbeTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeRebase
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeSuccessors
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedSelectedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Concrete joint frame availability ingredients -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Continue the actual joint selected states without erasing their member readiness.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/
theorem retainedFrame_next (X : FrameDispersal E) :
    ∀ s, JointGood X s → ∀ (R' : PacketRequest m n k b) (_ : LaterRequestExtension s.request R'),
        ∃ s', JointGood X s' ∧ R'.Refines s'.request ∧ LaterRequestExtension s.request s'.request ∧
          s'.request.retainedJoins = R'.retainedJoins ∧
          SamePacketPath (s.family.test ()) (s'.family.test ()) ∧
          (s.family.test ()).workingAnchor ≤ (s'.family.test ()).workingAnchor ∧
          (s'.evaluation ()).lift = (s.evaluation ()).lift ∧
          (∀ sign j, j ∈ s.request.retainedJoins →
            (s'.family.test ()).geometry.epsilon j = (s.family.test ()).geometry.epsilon j ∧
            ∀ u, ((s'.family.test ()).geometry.room sign j).start < u →
              ((s.family.test ()).geometry.room sign j).start < u →
              ((s'.family.test ()).geometry.room sign j).good u =
                ((s.family.test ()).geometry.room sign j).good u) ∧
          (∀ sign j, j ∈ s.request.retainedJoins →
            ∀ z ∈ ((s'.family.test ()).geometry.room sign j).collar,
              ((s.family.test ()).geometry.room sign j).start < z.re →
                z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
          R'.collarWindowConstant ≤ s'.request.collarWindowConstant := by

  intro s hs R' hR'
  obtain ⟨s', hs', hc, hreq, hrooms', hready'⟩ :=
    suppliedState_continue_retained_ready X s hs.1.1.1.1 R' hR'
  have hfree : FollowsFreeRules (s'.family.test ()).path := by
    obtain ⟨⟨_, _, _, hsame, _, _, _⟩, _, _⟩ := hc
    obtain ⟨hfreeLog, hreference, _, huncapped, hanchor, _⟩ := hsame
    exact followsFreeRules_of_same_functions _ _ hfreeLog hreference huncapped hanchor hs.1.1.1.2
  have hgood : JointGood X s' := by
    change (((SuppliedState X s' ∧ FollowsFreeRules (s'.family.test ()).path) ∧
      ∃ R₀, s'.request = (X.plan R₀).working) ∧ ChartTestRooms E (s'.family.test ())) ∧
      MemberReady X (s'.family.test ())
    exact ⟨⟨⟨⟨hs', hfree⟩, R', hreq⟩, hrooms'⟩, hready'⟩
  rcases hc with ⟨⟨hRefines, hLater, hJoins, hSame, hAnchor, hLift, hGeometry⟩, hCollars, hWindow⟩
  exact ⟨s', hgood, hRefines, hLater, hJoins, hSame, hAnchor, hLift, hGeometry, hCollars, hWindow⟩

/-- Seed families use the same joint selected states and the fixed rate constant two.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem retainedFrame_anchorFamilies (X : FrameDispersal E) :
      ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
        (T : PacketTargets X.core (X.plan R).working),
        (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
        ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
          Nonempty (OrdinaryAnchorProfileData I) ∧
          (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
          (∀ q, ChartFrameBackgroundEvaluation E X.regular (I.evaluation q)) ∧
          Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
          Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
          (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
            (I.family.test q).path.referenceLog i u ≤
              2 * (I.family.test q).path.rate i u) ∧
          ∀ q, ∃ s, JointGood X s ∧ s.request = (X.plan R).working ∧
            HEq (s.family.test ()) (I.family.test q) ∧ (s.evaluation ()).lift = (I.evaluation q).lift := by
  classical
  intro p M R T hT
  obtain ⟨I, hProfile, hOrdinary, hBG, hGeometry, hForward, hRate, hSupplied, hFree, hRooms,
    hReady⟩ := exists_chart_seedFamily_ready X p M R T hT
  obtain ⟨Ev, hBounds, hEvLift, hEvBG⟩ :=
    X.chart_bounds R ℕ I.family I.comparisons hRooms I.evaluation hBG
  let I' : IndependentAnchorTests T (X.plan R).comparisons :=
    { I with
      evaluation := Ev
      coverage := PacketFamilyCoverage.of_bounds (Classical.choice hBounds).toUniformPacketBounds
      anchor_lift := fun q sign => by
        rw [hEvLift q]
        exact I.anchor_lift q sign }
  obtain ⟨profile⟩ := hProfile
  have hProfile' : Nonempty (OrdinaryAnchorProfileData I') := by
    refine ⟨{
      scalar := profile.scalar
      scalar_deriv := profile.scalar_deriv
      scalar_taylor := profile.scalar_taylor
      scalar_complex_jets := profile.scalar_complex_jets
      domain := ?_
      start := ?_
      anchor := ?_
      range := ?_
      values := ?_
      control := ?_ }⟩
    · intro q sign j
      simpa [I'] using profile.domain q sign j
    · intro q
      simpa [I'] using profile.start q
    · intro q
      simpa [I'] using profile.anchor q
    · intro q sign j z hz
      apply profile.range q sign j z
      simpa [I'] using hz
    · intro q z i
      simpa [I'] using profile.values q z i
    · simpa [I'] using profile.control
  have hOrdinary' : ∀ q z,
      OrdinaryConstraint b M ((I'.family.test q).ordinary.value z) := by
    simpa [I'] using hOrdinary
  have hSupplied' : ∀ q, SuppliedTest E (I'.family.test q) (I'.evaluation q).lift := by
    intro q
    obtain ⟨hlift, hepsilon, ⟨Cx, hdet⟩⟩ := hSupplied q
    exact ⟨(hEvLift q).trans hlift, hepsilon, ⟨Cx, hdet⟩⟩
  have hGeometry' : Nonempty (UniformAnchorGeometry I') := by
    apply UniformAnchorGeometry.ofFamilyEq (I := I') (I₀ := I) rfl
    exact Classical.choice hGeometry
  refine ⟨I', hProfile', hOrdinary', ?_, hBounds, ?_, ?_, ?_, ?_⟩
  · intro q
    exact hEvBG q
  · exact hGeometry'
  · simpa [I'] using hForward
  · intro q i u hu
    exact hRate q i u hu
  · intro q
    let s : PacketPathState X.core := chartMemberState I'.family I'.evaluation
      (Classical.choice hBounds) q
    refine ⟨s, ?_, rfl, ?_, rfl⟩
    · change (((SuppliedState X s ∧ FollowsFreeRules (s.family.test ()).path) ∧
        ∃ R₀, s.request = (X.plan R₀).working) ∧ ChartTestRooms E (s.family.test ())) ∧
        MemberReady X (s.family.test ())
      refine ⟨⟨⟨⟨?_, hFree q⟩, R, rfl⟩, ?_⟩, hReady q⟩
      swap
      · change ChartTestRooms E (I.family.test q)
        exact hRooms q
      constructor
      · change ChartFrameBackgroundEvaluation E X.regular (I'.evaluation q)
        exact hEvBG q
      · change SuppliedTest E (I'.family.test q) (I'.evaluation q).lift
        exact hSupplied' q
    · change HEq (I'.family.test q) (I'.family.test q)
      exact HEq.rfl
end Hilbert16.RawPackets.FrameDispersal
