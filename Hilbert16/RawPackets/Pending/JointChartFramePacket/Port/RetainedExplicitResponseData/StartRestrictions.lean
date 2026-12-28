import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Pending.PacketEvaluationStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.StartRestrictedFamilyControls
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.Restriction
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
/-! # Prescribed angular starts for joint frame families -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

private theorem transport_chartEvaluation (X : FrameDispersal E)
    {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T U) (Ev : PacketEvaluation X.core T)
    (hbg : ChartFrameBackgroundEvaluation E X.regular Ev)
    (hsup : SuppliedTest E T Ev.lift) (hrooms : ChartTestRooms E T) :
    ∃ Ev' : PacketEvaluation X.core U,
      ChartFrameBackgroundEvaluation E X.regular Ev' ∧
      SuppliedTest E U Ev'.lift ∧ ChartTestRooms E U ∧ Ev'.lift = Ev.lift := by
  subst hR
  cases eq_of_heq hT
  exact ⟨Ev, hbg, hsup, hrooms, rfl⟩

private theorem background_startRestriction (X : FrameDispersal E)
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s anchor : ℝ}
    (h : PacketTestStartRestriction T U s anchor)
    {Ev : PacketEvaluation X.core T} {Ev' : PacketEvaluation X.core U}
    (agree : PacketStartEvaluationAgreement Ev Ev')
    (hbg : ChartFrameBackgroundEvaluation E X.regular Ev) :
    ChartFrameBackgroundEvaluation E X.regular Ev' := by
  constructor
  · intro sign j z hz
    rw [h.domains sign j] at hz
    simpa only [chartFramePreimage, h.ordinary] using hbg.1 sign j hz.1
  · intro l sign label word z hz
    have hz' : z ∈ chartFramePreimage T E.domain := by
      simpa only [chartFramePreimage, h.ordinary] using hz
    calc
      (Ev'.backgroundRaw l sign label).jet word z =
          (Ev.backgroundRaw l sign label).jet word z :=
        congrFun (congrFun (agree.atom_jets (.backgroundRaw l sign label)) word) z
      _ = complexIndependentJet word ((flagFrameBackgroundRaw E X.regular l label).value none) (T.input z) :=
        hbg.2 l sign label word z hz'
      _ = complexIndependentJet word ((flagFrameBackgroundRaw E X.regular l label).value none) (U.input z) := by
        rw [h.input]

/-- Restricting an angular room preserves each member's coverage threshold.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/
private theorem memberReady_startRestriction (X : FrameDispersal E)
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s anchor : ℝ}
    (h : PacketTestStartRestriction T U s anchor) (ha : T.workingAnchor ≤ anchor)
    (ht : MemberReady X T) :
    MemberReady X U := by
  have hsub (sign : Bool) (j : Fin m) :
      (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain := by
    rw [h.domains sign j]
    exact inter_subset_left
  refine ⟨?_, fun c => ?_⟩
  · intro sign j z hz
    rw [h.path]
    exact ht.1 sign j z (hsub sign j hz)
  · obtain ⟨H, hcov, hready⟩ := ht.2 c
    refine ⟨H, ?_, ?_⟩
    · intro sign α z hw hd
      have hw' : T.InWindow H z.re :=
        ⟨(sub_le_sub_right (ha.trans_eq h.anchor.symm) _).trans hw.1, by rw [← h.path]; exact hw.2⟩
      simpa only [h.path, h.input] using
        hcov sign α z hw' (PacketTest.mainDemandAt_mono h.ownerRegion_subset hd)
    · intro sign j z hz
      rw [h.path]
      exact hready sign j z (hsub sign j hz)

/-- Register the prescribed angular cuts in the same saturated availability.
The original states supply chart evaluations; their jets are restricted before
new common chart bounds and actual member histories are chosen. Each finite
control order keeps its own common offset.
Source: 03-separation.tex:91–112,1211–1218,1237,1277–1284;
04-calculus.tex:46–77,93–158. -/
theorem retainedFrame_startRestrictions (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, JointGood X (V.state h))
    (hall : ∀ t, JointGood X t → ∃ h, V.state h = t)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (s anchor : ℕ → ℝ) (hS : SuppliedFreeCertified X R S)
    (hs : ∀ i, (S.family.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (S.family.test i).workingAnchor ≤ anchor i)
    (hback : ∀ i, s i = anchor i - R.backstep) :
    ∃ S' : SelectedHistoryFamily V 2 R,
      SuppliedFreeCertified X R S' ∧
      (∀ i, PacketTestStartRestriction (S.family.test i) (S'.family.test i) (s i) (anchor i)) ∧
      (∀ i, (S'.evaluation i).lift = (S.evaluation i).lift) ∧
      S'.family.threshold = S.family.threshold := by
  classical
  obtain ⟨R₀, hR₀⟩ := (hV (S.history 0)).1.1.2
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst R
  have hEv (i : ℕ) : ∃ Ev : PacketEvaluation X.core (S.family.test i),
      ChartFrameBackgroundEvaluation E X.regular Ev ∧
      SuppliedTest E (S.family.test i) Ev.lift ∧ ChartTestRooms E (S.family.test i) ∧
      Ev.lift = (S.evaluation i).lift := by
    have hstate := (hV (S.history i)).1
    obtain ⟨Ev, hbg, hsup, hrooms, hlift⟩ :=
      transport_chartEvaluation X (S.request i) (S.tests i)
        ((V.state (S.history i)).evaluation ()) hstate.1.1.1.1 hstate.1.1.1.2 hstate.2
    exact ⟨Ev, hbg, hsup, hrooms, hlift.trans (S.lifts i)⟩
  choose Ev hbg hsup hrooms hlift using hEv
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists S.family s anchor hs ha hback
  have hcutEv (i : ℕ) := packetEvaluation_startRestriction_exists (Q.tests i) (Ev i)
  choose EvCut agree using hcutEv
  have hroomsCut : ∀ i, ChartTestRooms E (Q.family.test i) := fun i =>
    PlannedFrom.restriction_chartRooms (Q.tests i) (hs i) (hrooms i)
  have hbgCut : ∀ i, ChartFrameBackgroundEvaluation E X.regular (EvCut i) := fun i =>
    background_startRestriction X (Q.tests i) (agree i) (hbg i)
  have hcov : Q.family.Covers (X.plan R₀).comparisons := by
    intro e he
    rw [X.plan_comparisons R₀] at he
    cases he
  obtain ⟨Ev', ⟨B⟩, hnewLift, hnewBG⟩ :=
    X.chart_bounds R₀ ℕ Q.family hcov hroomsCut EvCut hbgCut
  have hready (i : ℕ) : MemberReady X (S.family.test i) :=
    MemberReady.of_heq X (S.request i) (S.tests i) (hV (S.history i)).2
  have hmember (i : ℕ) : JointGood X (chartMemberState Q.family Ev' B i) := by
    refine ⟨?_, memberReady_startRestriction X (Q.tests i) (ha i) (hready i)⟩
    refine ⟨⟨⟨⟨hnewBG i, ?_⟩, Q.family.free_rules i⟩, R₀, rfl⟩, hroomsCut i⟩
    change SuppliedTest E (Q.family.test i) (Ev' i).lift
    rw [hnewLift i, (agree i).lifts]
    exact SuppliedTest.of_startRestriction (Q.tests i) (hsup i)
  choose history hhistory using fun i => hall _ (hmember i)
  obtain ⟨controls⟩ := uniformFamilyControls_startRestriction S.family S.controls Q ha
    (fun i => by linarith [hback i])
  let S' : SelectedHistoryFamily V 2 (X.plan R₀).working :=
    { family := Q.family
      evaluation := Ev'
      bounds := B
      history := history
      request := fun i => by rw [hhistory i]; rfl
      tests := fun i => by rw [hhistory i]; exact HEq.rfl
      lifts := fun i => by rw [hhistory i]; rfl
      forward := by
        intro H hH hcmp backstep hb
        rw [Q.threshold] at hcmp
        obtain ⟨N, hN⟩ := S.forward H hH hcmp backstep hb
        refine ⟨N, fun i hi u hu => ?_⟩
        rw [(Q.tests i).path]
        apply hN i hi u
        rw [(Q.tests i).anchor] at hu
        exact (sub_le_sub_right (ha i) backstep).trans hu
      clock_split := by
        intro e he
        rw [Q.threshold] at he
        exact S.clock_split e he
      controls := controls
      anchors_far := tendsto_atTop_mono
        (fun i => by rw [(Q.tests i).anchor]; exact ha i) S.anchors_far
      rate := by
        intro i j u hu
        rw [(Q.tests i).path]
        rw [(Q.tests i).start] at hu
        exact S.rate i j u (lt_of_le_of_lt (hs i) hu) }
  have hexact : S'.Exact := fun i => ⟨_, hhistory i⟩
  refine ⟨S', ⟨suppliedFreeState_exactGrowth X V (fun h => (hV h).1) S' hexact,
    chartFamilyStarts_startRestriction Q.tests ha hS.2⟩, Q.tests, ?_, Q.threshold⟩
  intro i
  exact (hnewLift i).trans ((agree i).lifts.trans (hlift i))

end Hilbert16.RawPackets.FrameDispersal
