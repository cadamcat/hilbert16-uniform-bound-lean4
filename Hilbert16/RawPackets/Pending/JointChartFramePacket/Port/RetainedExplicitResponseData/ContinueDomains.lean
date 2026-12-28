import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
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
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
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
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.UniformReady
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.GeometryDomains
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamilyFreeRules
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeAimedTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeContinueFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeExactGrowth
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeGrowthAt
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeProbeTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedSelectedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Same-index continuation retaining the original angular domains -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

open private member_supplied from
  Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeContinueFamily

/-- Keep the continued tests and the original room inclusions when choosing histories.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem retainedFrame_continueFamily_with_domains (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, JointGood X (V.state h))
    (hall : ∀ s, JointGood X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) := by
  classical
  have hmem := member_supplied X (fun h => (hV h).1) S
  obtain ⟨D, ordinaryTaylor⟩ :=
    exists_continueAllShifts_geometryData_withTaylor X S hmem R' hext hval hkeep hstarts
  obtain ⟨baseShift, hbase0, hbaseBack, Tall, hTT, hpath, hvalue, hanchor, hstart,
      hrooms, hlog, hcontext, hepsilon, hretained, hrate, hcontrols, hphase, hstartsTall, hdomains⟩ :=
    retainedGeometry_with_domains X S hmem R' hext hval hkeep hstarts D ordinaryTaylor
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R' Tall hrooms
  obtain ⟨Hm, hHm_cmp, hHm⟩ := X.member_cover R' _ Tall hrooms
  have hHccf : Hc.ClockFree := fun e he => by
    rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, -, hj⟩ <;> rw [hj] <;>
      simp [RateExpression.ClockFree]
  have hHcex : ∀ e ∈ Hc.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
    · obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
      exact ⟨t, ht, hj.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons i j hij
      exact ⟨t, ht, hj.trans hte.symm⟩
  obtain ⟨Ucc, hUcc⟩ := ControlledPacketTests.exists_uniformReady S.family S.forward Hc hHccf hHcex
  have hHmcf : Hm.ClockFree := fun e he => by
    rcases hHm_cmp e he with ⟨j, hj⟩ | ⟨i, j, -, hj⟩ <;> rw [hj] <;>
      simp [RateExpression.ClockFree]
  have hHmex : ∀ e ∈ Hm.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hHm_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
    · obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
      exact ⟨t, ht, hj.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons i j hij
      exact ⟨t, ht, hj.trans hte.symm⟩
  obtain ⟨Ucm, hUcm⟩ := ControlledPacketTests.exists_uniformReady S.family S.forward Hm hHmcf hHmex
  let ms := max (baseShift + 3)
    (max Ucc Ucm + S.family.anchorFloor + (X.plan R').working.backstep + 5)
  have hmsBase : baseShift + 3 ≤ ms := le_max_left _ _
  have hmsTime : max Ucc Ucm + S.family.anchorFloor +
      (X.plan R').working.backstep + 5 ≤ ms := le_max_right _ _
  refine ⟨ms, by linarith, by linarith, fun shift hshift => ?_⟩
  let si : {s : ℝ // baseShift ≤ s} := ⟨shift, by linarith⟩
  let Tf := Tall.reindex (fun q : ℕ => (si, q))
  have hp : ∀ q, (Tf.test q).path = (S.family.test q).path := fun q => hpath (si, q)
  have hv : ∀ q, (Tf.test q).ordinary.value = (S.family.test q).ordinary.value :=
    fun q => hvalue (si, q)
  have ha : ∀ q, (Tf.test q).workingAnchor = (S.family.test q).workingAnchor + shift :=
    fun q => hanchor (si, q)
  have hs : ∀ q, (Tf.test q).geometry.commonStart =
      (S.family.test q).workingAnchor + shift - (X.plan R').working.backstep :=
    fun q => hstart (si, q)
  have hr : ∀ q, ChartTestRooms E (Tf.test q) := fun q => hrooms (si, q)
  have hl : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      ChartLogRegion (Tf.test q).path j z := fun q => hlog (si, q)
  have hc : ∀ q, ∃ Cx : ChartPathContext E (Tf.test q).path (Tf.test q).ordinary.value,
      ∀ sign j, (Tf.test q).geometry.determination sign j =
        chartDetermination E (Tf.test q).path (Tf.test q).ordinary.value
          Cx.region Cx.region_open Cx.analytic := fun q => hcontext (si, q)
  choose Cx hdet using hc
  have hfar : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      (S.family.test q).workingAnchor - R.backstep ≤ z.re ∧
        max Ucc Ucm ≤ z.re := by
    intro q sign j z hz
    have hzstart := hz.1
    rw [(Tf.test q).geometry.common_start sign j, hs q] at hzstart
    have hanch := (S.family.anchor_floor q).trans (S.family.test q).working_anchor_after_tuning
    constructor <;> linarith
  have hready : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      Hc.Ready (Tf.test q).path z.re := by
    intro q sign j z hz
    rw [hp q]
    obtain ⟨h1, h2⟩ := hfar q sign j z hz
    exact hUcc q z.re h1 ((le_max_left _ _).trans h2)
  have hready_m : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      Hm.Ready (Tf.test q).path z.re := by
    intro q sign j z hz
    rw [hp q]
    obtain ⟨h1, h2⟩ := hfar q sign j z hz
    exact hUcm q z.re h1 ((le_max_right _ _).trans h2)
  have hEv : ∀ q, ∃ Ev : PacketEvaluation X.core (Tf.test q),
      Ev.lift = (fun _ j => flagBandLift (Tf.test q).path j) ∧
        ChartFrameBackgroundEvaluation E X.regular Ev := fun q =>
    X.chart_evaluation (X.ordinary_chart R') (Tf.test q) (Cx q).region_open
      (Cx q).analytic (Cx q).smallest_free (hdet q) (hl q) Hc (hHc (si, q)) (hready q)
  choose Ev hEvl hEvc using hEv
  have hmready : ∀ q, MemberReady X (Tf.test q) := fun q =>
    ⟨hl q, fun c => ⟨Hm, hHm c (si, q), hready_m q⟩⟩
  have hST : ∀ q, SuppliedTest E (Tf.test q) (Ev q).lift := by
    intro q
    rw [hEvl q]
    exact ⟨rfl, hepsilon (si, q), Cx q, hdet q⟩
  have hcovTf : Tf.Covers (X.plan R').comparisons := by
    intro e he
    rw [X.plan_comparisons R'] at he
    cases he
  obtain ⟨Ev', ⟨B⟩, hEv'l, hEv'c⟩ := X.chart_bounds R' ℕ Tf hcovTf hr Ev hEvc
  have hmemberS : ∀ q, JointGood X (chartMemberState Tf Ev' B q) := by
    intro q
    refine ⟨⟨⟨⟨⟨hEv'c q, ?_⟩, ?_⟩, R', rfl⟩, ?_⟩, hmready q⟩
    · change SuppliedTest E (Tf.test q) (Ev' q).lift
      rw [hEv'l q]
      exact hST q
    · change FollowsFreeRules (Tf.test q).path
      exact Tf.free_rules q
    · change ChartTestRooms E (Tf.test q)
      exact hr q
  choose hist hhist using fun q => hall _ (hmemberS q)
  have hthreshold : Tf.threshold.comparisons = S.family.threshold.comparisons ++
      [(RateExpression.sinceAnchor, (0 : ℝ))] := hTT
  have hfwd : Tf.UniformClockFreeThresholds := by
    intro H' hH' hH'e backstep hbs
    have hH'e' : ∀ e ∈ H'.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
      intro e he
      obtain ⟨t, ht, hte⟩ := hH'e e he
      rw [hthreshold] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨t, ht, hte⟩
      · have ht' := List.mem_singleton.1 ht
        subst t
        have h := hH' e he
        rw [hte] at h
        simp [RateExpression.ClockFree] at h
    obtain ⟨N₀, hN₀⟩ := S.forward H' hH' hH'e' (backstep - shift) (by linarith)
    refine ⟨N₀, fun q hq u hu => ?_⟩
    rw [hp q]
    rw [ha q] at hu
    exact hN₀ q hq u (by linarith)
  have hclock : ∀ e ∈ Tf.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor := by
    intro e he
    rw [hthreshold] at he
    rcases List.mem_append.1 he with h | h
    · exact S.clock_split e h
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 h))
  have hanch : Tendsto (fun q => (Tf.test q).workingAnchor) atTop atTop := by
    simp_rw [ha]
    exact tendsto_atTop_add_const_right atTop shift S.anchors_far
  let S' : SelectedHistoryFamily V 2 (X.plan R').working :=
    { family := Tf
      evaluation := Ev'
      bounds := B
      history := hist
      request := fun q => by rw [hhist q]; rfl
      tests := fun q => by rw [hhist q]; exact HEq.rfl
      lifts := fun q => by rw [hhist q]; rfl
      forward := hfwd
      clock_split := hclock
      controls := Classical.choice (hcontrols si)
      anchors_far := hanch
      rate := fun q => hrate (si, q) }
  have hlift' : ∀ q, (S'.evaluation q).lift = (S.evaluation q).lift := fun q => by
    change (Ev' q).lift = _
    rw [hEv'l q, hEvl q, hp q, (hmem q).1.1]
  refine ⟨S', fun q => ⟨_, hhist q⟩, ?_, ?_, ?_, ?_, hphase si, ?_, fun q => hdomains (si, q)⟩
  · refine Filter.Eventually.of_forall fun q => ?_
    change (Tf.test q).workingAnchor - (X.plan R').working.backstep - 2 ≤
      (Tf.test q).geometry.commonStart
    rw [ha q, hs q]
    linarith
  · intro q
    refine ⟨?_, ha q, hlift' q, hretained (si, q)⟩
    change SamePacketPath (S.family.test q) (Tf.test q)
    refine ⟨?_, ?_, ?_, ?_, ?_, (hv q).symm⟩ <;> rw [hp q]
  · intro e he
    refine ⟨e, ?_, rfl⟩
    change e ∈ Tf.threshold.comparisons
    rw [hthreshold]
    exact List.mem_append_left _ he
  · refine ⟨(RateExpression.sinceAnchor, (0 : ℝ)), ?_, rfl⟩
    change _ ∈ Tf.threshold.comparisons
    rw [hthreshold]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact hstartsTall.reindex (fun q => (si, q))

end Hilbert16.RawPackets.FrameDispersal
