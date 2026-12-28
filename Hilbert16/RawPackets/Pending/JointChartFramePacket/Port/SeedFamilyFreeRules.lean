import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorFree
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantConstraint
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.OneRateLayers.PathSupply.Pending.KindTail
import Hilbert16.OneRateLayers.PathSupply.Pending.OrdinaryRoomBound
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedFamilyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedJets
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.SeedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonLogThresholds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedControlledFamilyGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # Chart path supply in a chart frame: `SeedFamilyFreeRules`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

set_option hygiene false in
/-- The working request of a planned request (local notation). -/
local notation "𝒲" => (X.plan R).working

set_option hygiene false in
/-- The seed backstep of the working request (local notation). -/
local notation "𝔅" => seedBackstep (X.plan R).working

/-- The seed families assembled from chart variations of the seed paths: uniform
estimates and contours of the working order with rooms from
`anchor - backstep - 3`, the chart cut, late members, exponential ordinary tests,
evaluations from the chart coverage, selected chart paths from the per-path
estimates of every later order, and the chart rooms of the members.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:78–112,1335–1374`;
`04-calculus.tex:34–77,90–158,704–794`; `05-elimination.tex:724–727`. -/
theorem exists_chart_seedFamily_of_supply (X : FrameDispersal E) (p : ℕ)
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ)))
    (P : ℕ → FreePath F) (hP : SeedChartPaths X R T P)
    (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T)) (hSup : Sup.path = P) :
    ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, ChartFrameBackgroundEvaluation E X.regular (I.evaluation q)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, FollowsFreeRules (I.family.test q).path) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) ∧
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q, MemberReady X (I.family.test q)) := by
  classical
  have hB0 : 0 < 𝔅 := seedBackstep_pos 𝒲
  have hB2 : 𝔅 / 2 = (𝒲).backstep + 3 := by unfold seedBackstep; ring
  have hbs := (𝒲).backstep_nonnegative
  set N := (𝒲).jetOrder + (𝒲).taylorOrder with hN
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof T.flag_saturated hB0.le
    (seedPaths T) N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := exists_uniformContours_seed U hB0 (𝒲).minimumSideWeight 2
    (𝒲).minimumSideWeight_positive ⟨le_rfl, by norm_num⟩ (seedCeiling 𝒲) (seedCeiling_pos 𝒲)
    T.flag_saturated (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseRate, hBaseKind, hBaseFar, hBaseForward, hBaseGeometry⟩ :=
    exists_seedControlledFamily_geometry X R T P hP Sup hSup hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -⟩ := hBaseGeometry i
    exact hr
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨Hm, hHm_cmp, hHm_cov⟩ := X.member_cover R ℕ TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := seed_tail_ready V T.flag_saturated hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  obtain ⟨qMember, hMember⟩ := seed_tail_ready V T.flag_saturated hJ1 Hm
    (fun e he => standardKind_of_chartComparison (hHm_cmp e he))
  let shift := max qCore qMember
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let t := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo := fun i => hBaseGeometry (i + shift)
  have hgeo' : ∀ i,
      let t := Tf.test i
      (t.path.start = (V.path (i + q₀)).anchor - (X.plan R).working.backstep ∧
        t.path.anchor = (V.path (i + q₀)).anchor ∧ t.path.freeLog = (V.path (i + q₀)).freeLog ∧
        t.path.referenceLog = (V.path (i + q₀)).referenceLog ∧
        t.path.referenceBackground = (V.path (i + q₀)).referenceBackground) ∧
      (t.ordinary.value = seedOrdinary T (i + q₀) ∧
        t.ordinary.start = (V.path (i + q₀)).anchor - (X.plan R).working.backstep - 1 ∧
        t.ordinary.domain = {z | (V.path (i + q₀)).anchor - (X.plan R).working.backstep - 1 <
          z.re ∧ |z.im| < 1} ∧
        t.ordinary.real_reference = fun u j => b j +
          (T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j) - b j) *
            Real.exp (-(seedRate (X.plan R).working / (1 + |((seedPaths T).path (i + q₀)).anchor|) *
              (u - ((seedPaths T).path (i + q₀)).anchor)) ^ 2)) ∧
      t.workingAnchor = (V.path (i + q₀)).anchor ∧
      (t.geometry.commonStart = (V.path (i + q₀)).anchor - (X.plan R).working.backstep ∧
        t.geometry.constant ≤ UC.constant ∧ (∀ u, t.geometry.error.value u ≤ UC.error.value u) ∧
        t.geometry.polylogPower ≤ UC.polylogPower ∧
        t.geometry.bufferPower ≤ max UC.bufferPower 6 ∧
        t.geometry.sideWeight =
          max (X.plan R).working.minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F) ∧
        ∀ j, t.geometry.epsilon j = seedCeiling (X.plan R).working j) ∧
      (∀ sign j, (t.geometry.room sign j).domain ⊆
        angularRange (V.path (i + q₀)) j V.width ((V.path (i + q₀)).anchor - seedBackstep (X.plan R).working)) ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
        (t.geometry.determination sign j).background z l = E.background (seedOrdinary T (i + q₀) z) l) ∧
      (∀ sign, ((V.path (i + q₀)).anchor : ℂ) ∈ (t.geometry.room sign T.firstBand).domain) ∧
      SuppliedTest E t (fun _ j => flagBandLift t.path j) ∧
      FollowsFreeRules t.path ∧ t.ordinary.halfWidth = 1 ∧ ChartTestRooms E t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc] using hgeo i
  have hEval : ∀ i, ∃ Ev : PacketEvaluation X.core (t i),
      Ev.lift = (fun _ j => flagBandLift (t i).path j) ∧
        ChartFrameBackgroundEvaluation E X.regular Ev := by
    intro i
    obtain ⟨hpath, -, -, hgeom, -, -, -, hsup, -, -, -, hlog⟩ := hgeo' i
    obtain ⟨Cx, hCx⟩ := hsup.2.2
    have hready : ∀ sign j z, z ∈ ((t i).geometry.room sign j).domain → Hc.Ready (t i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(t i).geometry.common_start sign j, hgeom.1] at hre
      rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - 𝔅 < z.re
        linarith) e he
    exact X.chart_evaluation (X.ordinary_chart R) (t i) Cx.region_open Cx.analytic
      Cx.smallest_free hCx hlog Hc (hHc (i + shift)) hready
  choose original hLift hBackground using hEval
  have covers : Tf.Covers (X.plan R).comparisons := by
    intro e he
    rw [X.plan_comparisons R] at he
    cases he
  obtain ⟨Ev, ⟨B⟩, hSame, hEvc⟩ := X.chart_bounds R ℕ Tf covers
    (fun i => hBaseRooms (i + shift)) original hBackground
  have hEvl := fun i => (hSame i).trans (hLift i)
  have ht : ∀ i,
      let t := t i
      let Ev := Ev i
      (t.path.start = (V.path (i + q₀)).anchor - (𝒲).backstep ∧
        t.path.anchor = (V.path (i + q₀)).anchor ∧ t.path.freeLog = (V.path (i + q₀)).freeLog ∧
        t.path.referenceLog = (V.path (i + q₀)).referenceLog ∧
        t.path.referenceBackground = (V.path (i + q₀)).referenceBackground) ∧
      (t.ordinary.value = seedOrdinary T (i + q₀) ∧
        t.ordinary.start = (V.path (i + q₀)).anchor - (𝒲).backstep - 1 ∧
        t.ordinary.domain = {z | (V.path (i + q₀)).anchor - (𝒲).backstep - 1 < z.re ∧ |z.im| < 1} ∧
        t.ordinary.real_reference = fun u j => b j +
          (T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j) - b j) *
            Real.exp (-(seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|) *
              (u - ((seedPaths T).path (i + q₀)).anchor)) ^ 2)) ∧
      t.workingAnchor = (V.path (i + q₀)).anchor ∧
      (t.geometry.commonStart = (V.path (i + q₀)).anchor - (𝒲).backstep ∧
        t.geometry.constant ≤ UC.constant ∧ (∀ u, t.geometry.error.value u ≤ UC.error.value u) ∧
        t.geometry.polylogPower ≤ UC.polylogPower ∧
        t.geometry.bufferPower ≤ max UC.bufferPower 6 ∧
        t.geometry.sideWeight =
          max (𝒲).minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F) ∧
        ∀ j, t.geometry.epsilon j = seedCeiling 𝒲 j) ∧
      (∀ sign j, (t.geometry.room sign j).domain ⊆
        angularRange (V.path (i + q₀)) j V.width ((V.path (i + q₀)).anchor - 𝔅)) ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
        (t.geometry.determination sign j).background z l =
          E.background (seedOrdinary T (i + q₀) z) l) ∧
      (∀ sign, ((V.path (i + q₀)).anchor : ℂ) ∈ (t.geometry.room sign T.firstBand).domain) ∧
      Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartFrameBackgroundEvaluation E X.regular Ev ∧ SuppliedTest E t Ev.lift ∧
      FollowsFreeRules t.path ∧ t.ordinary.halfWidth = 1 ∧ ChartTestRooms E t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) := by
    intro i
    obtain ⟨hpath, hord, hwork, hgeom, hbr, hbg, hanchor, hsup, hfree, hwidth, hrooms, hlog⟩ := hgeo' i
    exact ⟨hpath, hord, hwork, hgeom, hbr, hbg, hanchor, hEvl i, hEvc i,
      by simpa only [hEvl i] using hsup, hfree, hwidth, hrooms, hlog⟩
  obtain ⟨Kb, -, hKb⟩ := ordinaryRoom_bounded (𝒲).ordinary
  have hinput : ∀ i, (t i).input (t i).workingAnchor =
      fun j => (T.point ((seedPaths T).subsequence (i + q₀)) j : ℂ) := by
    intro i
    obtain ⟨hpath, ⟨hval, -⟩, hwork, -⟩ := ht i
    have ha := V.same_anchor (i + q₀)
    funext j
    unfold PacketTest.input
    rw [hwork, hval, hpath.2.2.1, V.same_free, ha]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      unfold seedOrdinary
      rw [expInterpolant_anchor]
    | right l =>
      rw [Fin.append_right]
      exact targets_anchor_free T (seedPaths T) (i + q₀) l
  have hfar : ∀ e ∈ Tf.threshold.comparisons,
      Tendsto (fun i => e.1.eval (Tf.test i).path (Tf.test i).workingAnchor) atTop atTop := by
    intro e he
    refine tendsto_atTop.2 fun c => ?_
    obtain ⟨q₃, hq₃⟩ := standardKind_tail_large V T.flag_saturated hJ1 (hThk e he) c
    refine eventually_atTop.2 ⟨q₃, fun i hi => ?_⟩
    obtain ⟨hpath, -, hwork, -⟩ := ht i
    change c ≤ e.1.eval (t i).path (t i).workingAnchor
    rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1, hwork]
    exact hq₃ (i + q₀) (by omega) _ (by
      change (V.path (i + q₀)).anchor - 𝔅 < _
      linarith)
  let I : IndependentAnchorTests T (X.plan R).comparisons :=
    { subsequence := fun i => (seedPaths T).subsequence (i + q₀)
      strictMono := (seedPaths T).strictMono.comp (fun x y h => Nat.add_lt_add_right h q₀)
      family := Tf
      evaluation := Ev
      comparisons := covers
      coverage := ⟨B.threshold, B.threshold_expressions, B.coverage⟩
      anchor_input := hinput
      anchor_room := fun i sign => by
        obtain ⟨-, -, hwork, -, -, -, hanc, -⟩ := ht i
        change ((t i).workingAnchor : ℂ) ∈ _
        rw [hwork]
        exact hanc sign
      anchor_lift := fun i sign => by
        obtain ⟨-, -, -, -, -, -, -, hlift, -⟩ := ht i
        rw [hlift]
        show flagBandLift (t i).path T.firstBand = T.lift _
        rw [T.lift_real]
        unfold flagBandLift
        rw [if_pos T.firstBand_zero, X.realLift_frame]
      anchors_far := hfar
      threshold_clockFree := fun e he => by
        rcases hThk e he with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j, -, hj⟩ | ⟨i, j, -, hj⟩ <;>
          simp [hj, RateExpression.ClockFree] }
  refine ⟨I, ?_, ?_, ⟨?_⟩, ?_, ?_, ?_⟩
  · intro i z
    obtain ⟨-, ⟨hval, -⟩, -⟩ := ht i
    change OrdinaryConstraint b M ((t i).ordinary.value z)
    rw [hval]
    exact expInterpolant_constraint b _ M (hT _) _ _ z
  · intro i
    obtain ⟨-, -, -, -, -, -, -, -, hcbe, -⟩ := ht i
    exact hcbe
  · exact
      { start := 0
        path_bound := fun i => by
          obtain ⟨hpath, -, hwork, -⟩ := ht i
          change (t i).path.start ≤ max ((t i).workingAnchor - (𝒲).backstep) 0
          rw [hpath.1, hwork]
          exact le_max_left _ _
        polylogPower := UC.polylogPower
        polylog_bound := fun i => by
          obtain ⟨-, -, -, hgeom, -⟩ := ht i
          exact hgeom.2.2.2.1
        bufferPower := max UC.bufferPower 6
        buffer_bound := fun i => by
          obtain ⟨-, -, -, hgeom, -⟩ := ht i
          exact hgeom.2.2.2.2.1
        sideWeight := max (𝒲).minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F)
        side_weight_bound := fun i => by
          obtain ⟨-, -, -, hgeom, -⟩ := ht i
          exact le_of_eq hgeom.2.2.2.2.2.1
        epsilon := seedCeiling 𝒲
        epsilon_positive := seedCeiling_pos 𝒲
        epsilon_fixed := fun i j => by
          obtain ⟨-, -, -, hgeom, -⟩ := ht i
          exact hgeom.2.2.2.2.2.2 j }
  · intro H hH bk hbk
    have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
      intro e he
      obtain ⟨t', ht', heq⟩ := hH e he
      rw [heq]
      exact hThk t' ht'
    obtain ⟨q₃, hq₃⟩ := seed_tail_ready V T.flag_saturated hJ1 H hHk
    refine ⟨q₃, fun i hi u hu e he => ?_⟩
    obtain ⟨hpath, -, hwork, -⟩ := ht i
    change (t i).workingAnchor - bk ≤ u at hu
    change e.2 ≤ e.1.eval (t i).path u
    rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1]
    rw [hwork] at hu
    exact hq₃ (i + q₀) (by omega) u (by
      change (V.path (i + q₀)).anchor - 𝔅 < u
      linarith) e he
  · intro i j u hu
    obtain ⟨hpath, -, -, hgeom, -⟩ := ht i
    change (t i).geometry.commonStart < u at hu
    rw [hgeom.1] at hu
    have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
    have h1 := (H.first_bounds j u (by linarith)).1
    change (t i).path.referenceLog j u ≤ 2 * deriv ((t i).path.referenceLog j) u
    rw [hpath.2.2.2.1]
    unfold FreePath.rate at h1
    linarith
  · -- The strengthened ht certificate retains SuppliedTest and free rules
    -- for the SAME chosen t i. Select the common scalar Gaussian from
    -- seedOrdinary on that same family, with its common finite controls.
    -- Source: 02-flags.tex:288–407; 03-separation.tex:106–112.
    have hlateRate : ∀ i, 2 * seedRate 𝒲 ≤ ((seedPaths T).path (i + q₀)).anchor := by
      intro i
      simpa only [q₀, Nat.add_assoc, V.same_anchor] using hBaseRate (i + shift)
    have hρ : 0 < seedRate 𝒲 := (seedRate_spec 𝒲).1
    let α : ℕ → ℝ := fun i => ((seedPaths T).path (i + q₀)).anchor
    let δ : ℕ → ℝ := fun i => seedRate 𝒲 / (1 + |α i|)
    have hαnonneg : ∀ i, 0 ≤ α i := fun i =>
      le_trans (le_of_lt (mul_pos (by norm_num) hρ)) (hlateRate i)
    have hδpos : ∀ i, 0 < δ i := fun i => by dsimp [δ]; exact div_pos hρ (by positivity)
    have hδle : ∀ i, δ i ≤ seedRate 𝒲 / (1 + |α i|) := fun _ => le_rfl
    have hδrate : ∀ i, δ i ≤ seedRate 𝒲 := fun i => by
      dsimp [δ]; exact div_le_self hρ.le (by have := abs_nonneg (α i); linarith)
    have hδsmall : ∀ i, δ i ≤ 1 / 2 := by
      intro i; have ha := hαnonneg i
      change seedRate 𝒲 / (1 + |α i|) ≤ 1 / 2
      rw [abs_of_nonneg ha, div_le_iff₀ (by positivity)]
      nlinarith [hρ, hlateRate i]
    let theta : ℕ → ℂ → ℂ := fun i z => Complex.exp (-((δ i : ℂ) * (z - α i)) ^ 2)
    have hthetaNorm (i : ℕ) (z : ℂ) :
        ‖theta i z‖ = Real.exp (-(δ i * (z.re - α i)) ^ 2 + (δ i * z.im) ^ 2) := by
      dsimp only [theta]; rw [Complex.norm_exp]; congr 1
      have hmulre : ((δ i : ℂ) * (z - α i)).re = δ i * (z.re - α i) := by simp
      have hmulim : ((δ i : ℂ) * (z - α i)).im = δ i * z.im := by simp
      have hsq : (((δ i : ℂ) * (z - α i)) ^ 2).re = (δ i * (z.re - α i)) ^ 2 - (δ i * z.im) ^ 2 := by
        rw [pow_two, Complex.mul_re, hmulre, hmulim]; ring
      rw [Complex.neg_re, hsq]; ring
    have hthetaSmall : ∀ i z, |z.im| ≤ 1 → ‖theta i z‖ ≤ 2 := by
      intro i z him
      rw [hthetaNorm]
      have hprod : |δ i * z.im| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (le_of_lt (hδpos i))]
        calc δ i * |z.im| ≤ δ i * 1 := mul_le_mul_of_nonneg_left him (le_of_lt (hδpos i))
          _ ≤ 1 / 2 := by simpa using hδsmall i
      have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
        have h := Real.le_log_one_add_of_nonneg (x := 1) (by norm_num); norm_num at h; nlinarith
      have hexp : Real.exp (1 / 4) ≤ 2 := by
        exact (Real.exp_le_exp.mpr hlog2).trans_eq (Real.exp_log (by norm_num))
      have hsq : (δ i * z.im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (δ i * z.im)]
      exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (δ i * (z.re - α i))])).trans hexp
    have hprofileTests : ∀ i, ∃ O : OrdinaryTest 1 (0 : Space 1) (𝒲).jetOrder,
        O.value = expInterpolant (fun _ : Fin 1 => 0) (fun _ => 1) (δ i) (α i) ∧
        O.start = α i - 𝔅 / 2 - 1 ∧ O.halfWidth = 1 ∧
        O.domain = {z | α i - 𝔅 / 2 - 1 < z.re ∧ |z.im| < 1} ∧
        O.real_reference = fun u j => Real.exp (-(δ i * (u - α i)) ^ 2) := by
      intro i
      obtain ⟨O, hvalue, hstart, hwidth, hdomain, href⟩ := exists_expInterpolant_test_at
        (fun _ : Fin 1 => 0) (fun _ => 1) (hδpos i) (α i) (𝒲).jetOrder (α i - 𝔅 / 2 - 1)
      refine ⟨O, hvalue, hstart, hwidth, hdomain, ?_⟩
      funext u j; fin_cases j; simpa using congrFun (congrFun href u) (0 : Fin 1)
    choose scalar hscalarSpec using hprofileTests
    have hscalarValue (i : ℕ) (z : ℂ) : (scalar i).value z 0 = theta i z := by rw [(hscalarSpec i).1]; simp [theta, expInterpolant]
    have hscalarReal (i : ℕ) : (scalar i).real_reference = fun u j => Real.exp (-(δ i * (u - α i)) ^ 2) := (hscalarSpec i).2.2.2.2
    have hscalarDomain (i : ℕ) : (scalar i).domain = {z | α i - 𝔅 / 2 - 1 < z.re ∧ |z.im| < 1} := (hscalarSpec i).2.2.2.1
    obtain ⟨μp, Mp, hMp, hseedJets⟩ := seedJet_bounds (seedRate 𝒲) (𝔅 / 2 + 1)
      (max Kb 1) (seedRate_spec 𝒲).1 (by positivity)
      (max (𝒲).jetOrder (𝒲).taylorOrder + 1)
    set Jp := max (𝒲).jetOrder (𝒲).taylorOrder with hJp
    have hpathStart : ∀ i, (t i).path.start = α i - (𝒲).backstep := by
      intro i; obtain ⟨hpath, -, -, -, -, -, -, -, -, -, -⟩ := ht i; rw [hpath.1, V.same_anchor]
    have hscalarJets : ∀ i r u, r ≤ Jp + 1 → (t i).path.start ≤ u →
        ‖realJet r (fun v => ((scalar i).real_reference v 0 : ℂ)) u‖ ≤ Mp ∧
        (0 < r → ‖realJet r (fun v => ((scalar i).real_reference v 0 : ℂ)) u‖ ≤ μp.value u) := by
      intro i r u hr hforward
      have hboundary : α i - (𝔅 / 2 + 1) < u := by rw [hpathStart i] at hforward; linarith
      have hreal : (fun v => ((scalar i).real_reference v 0 : ℂ)) =
          (fun v => ((0 + 1 * Real.exp (-(δ i * (v - α i)) ^ 2) : ℝ) : ℂ)) := by funext v; rw [hscalarReal i]; simp
      rw [hreal]
      have h := hseedJets 0 1 (α i) (δ i) (hδpos i) (hδle i) (by simp)
        (by simpa using (le_max_right Kb 1)) r u (by omega) hboundary
      exact ⟨h.1, h.2⟩
    set Cauchy := (Jp + 1).factorial * Real.exp (4 * (seedRate 𝒲) ^ 2) with hCauchy
    have hCauchyPos : 0 < Cauchy := by positivity
    have hthetaBound : ∀ i z, |z.im| ≤ 2 →
        ‖theta i z‖ ≤ Real.exp (4 * (seedRate 𝒲) ^ 2) := by
      intro i z him
      rw [hthetaNorm]
      have hprod : |δ i * z.im| ≤ 2 * seedRate 𝒲 := by
        rw [abs_mul, abs_of_nonneg (le_of_lt (hδpos i))]
        calc δ i * |z.im| ≤ δ i * 2 := mul_le_mul_of_nonneg_left him (le_of_lt (hδpos i))
          _ ≤ seedRate 𝒲 * 2 := mul_le_mul_of_nonneg_right (hδrate i) (by norm_num)
          _ = 2 * seedRate 𝒲 := by ring
      have hsq : (δ i * z.im) ^ 2 ≤ (2 * seedRate 𝒲) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (δ i * z.im)]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (δ i * (z.re - α i))]
    have hthetaAnalytic : ∀ i z, AnalyticAt ℂ (theta i) z := by
      intro i z
      simpa [theta, expInterpolant] using
        (analyticAt_pi_iff.mp
          (expInterpolant_analyticAt (fun _ : Fin 1 => 0) (fun _ => 1) (δ i) (α i) z)) 0
    have hthetaDeriv : ∀ i z, |z.im| ≤ 1 →
        ‖iteratedDeriv (Jp + 1) (theta i) z‖ ≤ Cauchy := by
      intro i z hz
      have hdiff : DifferentiableOn ℂ (theta i) (Metric.closedBall z 1) := by
        intro w hw
        exact (hthetaAnalytic i w).differentiableAt.differentiableWithinAt
      have hbound : ∀ w ∈ Metric.closedBall z 1, ‖theta i w‖ ≤ Real.exp (4 * (seedRate 𝒲) ^ 2) := by
        intro w hw
        have hdist : ‖w - z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have himdiff : |w.im - z.im| ≤ 1 :=
          by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans hdist
        have him : |w.im| ≤ 2 := by
          calc |w.im| = |(w.im - z.im) + z.im| := by congr 1 <;> ring
            _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
            _ ≤ 2 := by linarith
        exact hthetaBound i w him
      have h := norm_iteratedDeriv_le_of_closedBall (by norm_num : (0 : ℝ) < 1)
        hdiff hbound (Jp + 1)
      simpa [Cauchy, hCauchy] using h
    have hroomImag : ∀ i sign j z, z ∈ ((t i).geometry.room sign j).domain → |z.im| < 1 := by
      intro i sign j z hz
      have hOrd := ((t i).room_ordinary_range hz).1
      obtain ⟨-, ⟨-, -, hdom, -⟩, -⟩ := ht i
      rw [hdom] at hOrd
      exact hOrd.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨_, _, _, _, _, _, _, _, _, hsup, _⟩ := ht i
      exact hsup
    · intro i
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hfree, _⟩ := ht i
      exact hfree
    · intro i
      exact (ht i).2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact ⟨{
        scalar := scalar
        scalar_deriv := ⟨1 * Real.exp (seedRate 𝒲 ^ 2) * (seedRate 𝒲 + 2 * seedRate 𝒲 ^ 2),
          fun i sign j z hz _ => by
          rw [(hscalarSpec i).1]
          exact expInterpolant_deriv_le _ _ (δ i) (α i) (seedRate 𝒲) 1 (hδpos i).le (hδrate i)
            zero_le_one (fun _ => by simp) z (hroomImag i sign j z hz)⟩
        scalar_taylor := by
          intro M
          refine Hilbert16.TerminalAtlas.InitialChartData.gaussianDerivativeTaylor scalar
            (fun i sign j => ((t i).geometry.room sign j).domain)
            (fun _ => 1) δ α (seedRate 𝒲) 1 (fun i => (hδpos i).le) hδrate
            (fun _ _ => by simp) hroomImag (fun i => (hscalarSpec i).1) (fun i => ?_) M
          simpa using hscalarReal i
        scalar_complex_jets := by
          refine ⟨(((𝒲).jetOrder + 1).factorial : ℝ) *
            Real.exp (4 * (seedRate 𝒲) ^ 2), by positivity, ?_⟩
          intro r hr i sign j z hz _
          have hvalue : (fun w => (scalar i).value w 0) =
              Hilbert16.TerminalAtlas.InitialChartData.gaussianProfile (δ i) (α i) := by
            funext w
            rw [hscalarValue]
            rfl
          rw [hvalue, complexPathJet, ← iteratedDeriv_eq_iterate]
          exact (Hilbert16.TerminalAtlas.InitialChartData.gaussianProfile_iteratedDeriv_bound
            (α i) (hδpos i).le (hδrate i) r z (hroomImag i sign j z hz).le).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hr))
              (Real.exp_pos _).le)
        domain := by
          intro i sign j z hz
          obtain ⟨hpath, -, -, hgeom, -, -, -, -, -, -, -⟩ := ht i
          have hre : α i - (𝒲).backstep < z.re := by
            have hh := hz.1; rw [(t i).geometry.common_start sign j] at hh
            rw [hgeom.1, V.same_anchor] at hh; exact hh
          have him : |z.im| < 1 := hroomImag i sign j z hz
          rw [hscalarDomain i]
          exact ⟨by linarith, him⟩
        start := by
          intro i
          have ha : (t i).workingAnchor = α i := by
            obtain ⟨-, -, hwork, -⟩ := ht i; rw [hwork, V.same_anchor]
          rw [(hscalarSpec i).2.1, ha]
          linarith [hB2]
        anchor := by
          intro i
          have ha : (t i).workingAnchor = α i := by
            obtain ⟨-, -, hwork, -⟩ := ht i; rw [hwork, V.same_anchor]
          rw [ha, hscalarValue]
          simp [theta]
        range := by
          intro i sign j z hz
          rw [hscalarValue i z]
          exact hthetaSmall i z (le_of_lt (hroomImag i sign j z hz))
        values := by
          intro i z j
          obtain ⟨-, ⟨hvalue, -⟩, -, -, -, -, -, -, -, -, -⟩ := ht i
          rw [hvalue, hscalarValue]
          simp [I, seedOrdinary, expInterpolant, theta, α, δ]
          ring
        control := {
          constant := max Mp Cauchy
          constant_positive := lt_of_lt_of_le hMp (le_max_left _ _)
          smallJets := fun _ => μp
          real_jet_bound := by
            intro i j r hr u hu hforward
            fin_cases j
            have hj := (hscalarJets i r u (by omega)
              ((I.family.test i).path_backstep.trans hforward)).1
            exact hj.trans (le_max_left _ _)
          positive_jet_small := by
            intro _ i j r hrpos hr u hu hforward _
            fin_cases j
            exact (hscalarJets i r u (by omega)
              ((I.family.test i).path_backstep.trans hforward)).2 hrpos
          comparison := by
            intro i sign band j u v hz hforward
            let g : ℂ → ℂ := theta i
            have hg : DifferentiableOn ℂ g (scalar i).domain := by
              intro z hz'
              exact (hthetaAnalytic i z).differentiableAt.differentiableWithinAt
            let z : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
            have hzroom : z ∈ ((t i).geometry.room sign band).domain := by simpa [z] using hz
            have him : |v| < 1 := by
              have hh := hroomImag i sign band z hzroom
              have himz : z.im = v := by simp [z]
              simpa [himz] using hh
            have hsegAbs : ∀ x v : ℝ, x ∈ Set.uIcc (0 : ℝ) v → |x| ≤ |v| := by
              intro x v hx
              rcases Set.mem_uIcc.mp hx with ⟨hx0, hxv⟩ | ⟨hxv, hx0⟩
              · rw [abs_of_nonneg hx0, abs_of_nonneg (le_trans hx0 hxv)]; exact hxv
              · rw [abs_of_nonpos hx0, abs_of_nonpos (le_trans hxv hx0)]; exact neg_le_neg hxv
            have hseg : ∀ x ∈ Set.uIcc (0 : ℝ) v,
                ((u : ℂ) + Complex.I * (x : ℂ)) ∈ (scalar i).domain := by
              intro x hx
              apply (scalar i).forward_domain
              · have hu' : α i - (𝒲).backstep < u := by
                  have hh := hzroom.1
                  rw [(t i).geometry.common_start sign band] at hh
                  obtain ⟨hpath, -, -, hgeom, -⟩ := ht i
                  rw [hgeom.1, V.same_anchor] at hh
                  simpa [z] using hh
                have hscalarStart : α i - 𝔅 / 2 - 1 < u := by linarith
                calc
                  (scalar i).start = α i - 𝔅 / 2 - 1 := (hscalarSpec i).2.1
                  _ < u := hscalarStart
                  _ = ((u : ℂ) + Complex.I * (x : ℂ)).re := by simp
              · have habs := hsegAbs x v hx
                rw [((hscalarSpec i).2.2.1)]
                have himx' : ((u : ℂ) + Complex.I * (x : ℂ)).im = x := by simp
                rw [himx']
                exact lt_of_le_of_lt habs him
            have hM : ∀ x ∈ Set.uIcc (0 : ℝ) v,
                ‖iteratedDeriv (Jp + 1) g ((u : ℂ) + Complex.I * (x : ℂ))‖ ≤ Cauchy := by
              intro x hx
              have himx : |((u : ℂ) + Complex.I * (x : ℂ)).im| ≤ 1 := by
                have habs := hsegAbs x v hx
                have himx' : ((u : ℂ) + Complex.I * (x : ℂ)).im = x := by simp
                rw [himx']
                exact le_of_lt (lt_of_le_of_lt habs him)
              exact hthetaDeriv i _ himx
            have href : (fun w : ℝ => ((scalar i).real_reference w j : ℂ)) =ᶠ[𝓝 u]
                fun w => g (w : ℂ) := by
              filter_upwards [] with w
              fin_cases j
              rw [hscalarReal i]
              simp [g, theta]
            have hc := holomorphic_taylor_comparison (scalar i).domain_open hg href Jp hseg hM
              0 (Nat.zero_le _)
            fin_cases j
            change ‖(scalar i).value ((u : ℂ) + Complex.I * (v : ℂ)) 0 -
              realTaylor Jp (fun w => ((scalar i).real_reference w 0 : ℂ)) u v‖ ≤
                max Mp Cauchy * |v| ^ (Jp + 1)
            rw [hscalarValue]
            have hpow : 0 ≤ |v| ^ (Jp + 1) := pow_nonneg (abs_nonneg v) _
            have hbound := hc.trans
              (mul_le_mul_of_nonneg_right (le_max_right Mp Cauchy) hpow)
            simpa [g, realJet] using hbound
        }}⟩
    · intro i
      refine ⟨(ht i).2.2.2.2.2.2.2.2.2.2.2.2.2, fun c => ⟨Hm,
        hHm_cov c (i + shift),
        fun sign j z hz e he => ?_⟩⟩
      obtain ⟨hpath, -, -, hgeom, -⟩ := ht i
      have hre : (V.path (i + q₀)).anchor - (𝒲).backstep < z.re := by
        have h1 := hz.1
        rw [(t i).geometry.common_start sign j, hgeom.1] at h1
        exact h1
      change e.2 ≤ e.1.eval (t i).path z.re
      rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1]
      exact hMember (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - 𝔅 < z.re
        linarith) e he

end Hilbert16.RawPackets.FramePathSupply
