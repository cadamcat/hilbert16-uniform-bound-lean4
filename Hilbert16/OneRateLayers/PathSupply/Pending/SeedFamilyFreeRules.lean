import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsAnchorStarts
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.FlagPaths.VariationCapControl
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorFree
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantConstraint
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomDrift
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCutReal
import Hilbert16.OneRateLayers.PathSupply.Pending.KindDiverges
import Hilbert16.OneRateLayers.PathSupply.Pending.KindTail
import Hilbert16.OneRateLayers.PathSupply.Pending.OrdinaryRoomBound
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedJets
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SmallestFree
import Hilbert16.OneRateLayers.PathSupply.Pending.StandardThreshold
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.SeedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonLogThresholds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # Uniform seed families retaining their free-node formulas -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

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

/-- The original seed test data before selecting its chart evaluation. -/
private structure SeedTestSpec (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    {J : ℕ} {V : ControlledPathVariations (seedPaths T) J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (seedCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) : Prop where
  data :
      (t.path.start = (V.path q).anchor - (X.plan R).working.backstep ∧
        t.path.anchor = (V.path q).anchor ∧ t.path.freeLog = (V.path q).freeLog ∧
        t.path.referenceLog = (V.path q).referenceLog ∧
        t.path.referenceBackground = (V.path q).referenceBackground) ∧
      (t.ordinary.value = seedOrdinary T q ∧
        t.ordinary.start = (V.path q).anchor - (X.plan R).working.backstep - 1 ∧
        t.ordinary.domain = {z | (V.path q).anchor - (X.plan R).working.backstep - 1 <
          z.re ∧ |z.im| < 1} ∧
        t.ordinary.real_reference = fun u j => b j +
          (T.point ((seedPaths T).subsequence q) (Fin.castAdd k j) - b j) *
            Real.exp (-(seedRate (X.plan R).working / (1 + |((seedPaths T).path q).anchor|) *
              (u - ((seedPaths T).path q).anchor)) ^ 2)) ∧
      t.workingAnchor = (V.path q).anchor ∧
      (t.geometry.commonStart = (V.path q).anchor - (X.plan R).working.backstep ∧
        t.geometry.constant ≤ UC.constant ∧ (∀ u, t.geometry.error.value u ≤ UC.error.value u) ∧
        t.geometry.polylogPower ≤ UC.polylogPower ∧
        t.geometry.bufferPower ≤ max UC.bufferPower 6 ∧
        t.geometry.sideWeight =
          max (X.plan R).working.minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F) ∧
        ∀ j, t.geometry.epsilon j = seedCeiling (X.plan R).working j) ∧
      (∀ sign j, (t.geometry.room sign j).domain ⊆
        angularRange (V.path q) j V.width ((V.path q).anchor - seedBackstep (X.plan R).working)) ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
        (t.geometry.determination sign j).background z l = E.background (seedOrdinary T q z) l) ∧
      (∀ sign, ((V.path q).anchor : ℂ) ∈ (t.geometry.room sign T.firstBand).domain) ∧
      SuppliedTest E t (fun _ j => flagBandLift t.path j) ∧
      FollowsFreeRules t.path ∧ t.ordinary.halfWidth = 1 ∧ ChartTestRooms E t
  log_region : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z

private theorem exists_seedTest (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P)
    (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations (seedPaths T) J) (hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (seedOrdinary T q) (Sup.region q) (Sup.region_open q)
        (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (seedCeiling (X.plan R).working))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep (X.plan R).working / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max (X.plan R).working.minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F))
    (q : ℕ) (h : UC.first ≤ q)
    (herr : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      UC.error.value u < 1 / 4)
    (hexp : 4 ≤ Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    : ∃ t : PacketTest F n b (X.plan R).working,
      SeedTestSpec X R T UC q t := by
  classical
  have hB0 : 0 < 𝔅 := seedBackstep_pos 𝒲
  have hB2 : 𝔅 / 2 = (𝒲).backstep + 3 := by unfold seedBackstep; ring
  have hbs := (𝒲).backstep_nonnegative
  set s := (V.path q).anchor - (𝒲).backstep with hs_def
  have hs : (V.path q).start ≤ s := by have := V.backstep q; linarith
  have hsa : s < (V.path q).anchor := by
    have := (𝒲).backstep_positive; linarith
  have hs0s : (V.path q).anchor - 𝔅 / 2 ≤ s := by linarith
  have hes0 : Real.exp ((V.path q).anchor - 𝔅 / 2) ≤ Real.exp s := Real.exp_le_exp.2 hs0s
  have haX : (V.path q).anchor = ((seedPaths T).path q).anchor := V.same_anchor q
  -- contours of the member and the chart cut
  let CC := UC.construction q h
  have hG₀s : CC.geometry.commonStart ≤ s := by rw [(hUC q h).1]; exact hs0s
  have hG₀w : CC.geometry.sideWeight =
      max (𝒲).minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F) := (hUC q h).2
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low, hG₁real⟩ := AngularGeometry.exists_chartCut_real_at CC.geometry s hG₀s
  have hsG₁ : s ≤ G₁.commonStart := le_of_eq hG₁s.symm
  let P' := FreePath.withStart (V.path q) s hs hsa
  let G : AngularGeometry P' := AngularGeometry.withStart G₁ hs hsa hsG₁
  have hGcs : G.commonStart = s := by change G₁.commonStart = s; exact hG₁s
  have hG₁det : ∀ sign j, G₁.determination sign j = chartDetermination E (V.path q)
      (seedOrdinary T q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P' (seedOrdinary T q)
      (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    change BandDetermination.withStart (G₁.determination sign j) hs hsa = _
    rw [hG₁det sign j]
    rfl
  have hroom_re : ∀ sign j z, z ∈ (G.room sign j).domain → s < z.re := by
    intro sign j z hz
    have h1 := hz.1
    rw [G.common_start, hGcs] at h1
    exact h1
  have hGc : G.constant ≤ UC.constant := by
    change G₁.constant ≤ _; rw [hG₁c]; exact UC.bound q h
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1 := by
    intro sign j z hz
    have hre := hroom_re sign j z hz
    have h1 := G.angular_width sign j z hz
    have hr := exp_le_rate G sign j (show G.commonStart < z.re by rw [hGcs]; exact hre)
    have hexpre : Real.exp s ≤ Real.exp z.re := Real.exp_le_exp.2 hre.le
    have hpos : 0 < Real.exp z.re := Real.exp_pos _
    have hG0 := G.constant_positive
    calc |z.im| ≤ G.constant / P'.rate j z.re := h1
      _ ≤ G.constant / Real.exp z.re := div_le_div_of_nonneg_left hG0.le hpos hr
      _ < 1 := by rw [div_lt_one hpos]; linarith
  -- the ordinary test
  set x : Space n := fun j => T.point ((seedPaths T).subsequence q) (Fin.castAdd k j) with hx
  set δ := seedRate 𝒲 / (1 + |((seedPaths T).path q).anchor|) with hδ
  have hrate := seedRate_spec 𝒲
  have hδpos : 0 < δ := div_pos hrate.1 (by positivity)
  have hδle : δ ≤ seedRate 𝒲 :=
    div_le_self hrate.1.le (by have := abs_nonneg ((seedPaths T).path q).anchor; linarith)
  have hxs : (fun j => (x j : ℂ)) ∈ (𝒲).ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_expInterpolant_test_at b x hδpos
    ((seedPaths T).path q).anchor (𝒲).jetOrder (s - 1)
  have hOf : O.value = seedOrdinary T q := hOv
  let t : PacketTest F n b 𝒲 :=
    { path := P'
      ordinary := O
      workingAnchor := (V.path q).anchor
      working_anchor_after_tuning := le_rfl
      geometry := G
      geometry_order := by change _ ≤ G₁.jetOrder; rw [hG₁j]; exact CC.order
      side_weight_guard := by change _ ≤ G₁.sideWeight; rw [hG₁w]; exact CC.side_weight
      join_epsilon_guard := fun j => by
        change G₁.epsilon j ≤ _
        rw [hG₁e]
        exact (CC.epsilon_bound j).trans (min_le_left _ _)
      full_ordinary_range := fun sign j z hz _ => by
        have hre := hroom_re sign j z hz
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact ⟨by linarith, him⟩, ?_⟩
        rw [hOv]
        exact hrate.2 x hxs δ _ hδpos hδle z him.le
      backstep_room := by rw [hOs]; linarith
      path_backstep := by change s ≤ _; linarith
      geometry_backstep := by change G₁.commonStart = _; exact hG₁s }
  have hrooms : ChartTestRooms E t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]
      rfl
    · intro sign j u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁cut sign j u hu
    · change G₁.sidePower + 2 ≤ (G₁.bufferPower : ℝ)
      rw [hG₁p, CC.side_power, hG₁b]
      have : (6 : ℝ) ≤ ((max CC.geometry.bufferPower 6 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    · intro sign j hj u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁low sign j hj u hu
  have hfa : AnalyticOnNhd ℂ t.ordinary.value (Sup.region q) := by
    change AnalyticOnNhd ℂ O.value _
    rw [hOf]
    exact Sup.analytic q
  have hdet' : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value (Sup.region q) (Sup.region_open q) hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E P' hOf.symm rfl _ _ _ _
  have hdomX : (V.path q).domain = ((seedPaths T).path q).domain := by
    rw [hVp, hSup]; exact (hP q).1
  have hsmall : ∀ z ∈ t.path.domain,
      t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z :=
    explicit_smallestFree (seedPaths T) q t.path hdomX (V.same_free q)
  have hlowG : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P'.rate j u) ≤ (G.room sign j).lower u := fun sign j hj u hu =>
    hG₁low sign j hj u hu
  have hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z := by
    intro sign j z hz
    refine chartRooms_logRegion_of G hGdet hlowG s ?_ sign j z hz (hroom_re sign j z hz)
    intro u hu
    have hcs : G.commonStart < u := by rw [hGcs]; exact hu
    refine ⟨⟨?_, fun j => ?_⟩, hcs⟩
    · change G₁.error.value u < 1 / 4
      rw [hG₁err]
      exact lt_of_le_of_lt (UC.error_bound q h u) (herr u (by linarith))
    · exact le_trans hexp (le_trans (Real.exp_le_exp.2 (by linarith)) (exp_le_rate G true j hcs))
  -- the selected chart path
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (seedOrdinary T q),
      Cx.region = Sup.region q := by
    have h1 := exists_seedContext Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = seedCeiling 𝒲 j := by
    intro j
    change G₁.epsilon j = _
    rw [hG₁e]
    exact CC.epsilon_eq j (min_le_right _ _)
  refine ⟨t, ?_, hlog⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨hOf, by rw [hOs], hOd, hOr⟩, rfl,
    ⟨hGcs, hGc, fun u => ?_, ?_, ?_, ?_, heps⟩, ?_, ?_, ?_, ?_⟩
  · change G₁.error.value u ≤ _; rw [hG₁err]; exact UC.error_bound q h u
  · change G₁.polylogPower ≤ _; rw [hG₁pl]; exact UC.polylog_bound q h
  · change G₁.bufferPower ≤ _; rw [hG₁b]; exact max_le_max (UC.buffer_bound q h) le_rfl
  · change G₁.sideWeight = _; rw [hG₁w]; exact hG₀w
  · intro sign j z hz
    exact CC.broad_range sign j ((hG₁r sign j).2 hz)
  · intro sign j z _ l
    change (G.determination sign j).background z l = _
    rw [hGdet]
    rfl
  · intro sign
    have h1 := UC.anchor_room q h sign T.firstBand T.firstBand_zero
    exact hG₁real sign T.firstBand _ h1 (Complex.ofReal_im _)
      (by simpa only [Complex.ofReal_re] using hsa)
  · -- Retain the selected-test certificate and the same path's free formulas.
    -- Apply chartVariationSupply_followsFreeRules on the uncut supply path,
    -- use hVp, then followsFreeRules_withStart; do not infer full backstep
    -- from the clipped test. Source: 02-flags.tex:288–336; 03-separation.tex:106–112.
    have hCxreg : Cx.region = Sup.region q := hCx.trans hCx₀
    have hchart :
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic =
          chartDetermination E t.path t.ordinary.value (Sup.region q)
            (Sup.region_open q) hfa :=
      chartDetermination_congr E t.path rfl hCxreg Cx.region_open (Sup.region_open q)
        Cx.analytic hfa
    have hsupplied : SuppliedTest E t (fun _ j => flagBandLift t.path j) := by
      refine ⟨rfl, ?_, ⟨Cx, ?_⟩⟩
      · intro j
        rw [heps j]
        exact min_le_right _ _
      · intro sign j
        change t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic
        rw [hchart]
        exact hdet' sign j
    refine ⟨hsupplied, ?_, hOw, hrooms⟩
    have hseed : FollowsFreeRules (Sup.path q) :=
      chartVariationSupply_followsFreeRules E T Sup q
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact hseed
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar


/-- The seed families assembled from chart variations of the seed paths: uniform
estimates and contours of the working order with rooms from
`anchor - backstep - 3`, the chart cut, late members, exponential ordinary tests,
evaluations from the chart coverage, selected chart paths from the per-path
estimates of every later order, and the chart rooms of the members.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:78–112,1335–1374`;
`04-calculus.tex:34–77,90–158,704–794`; `05-elimination.tex:724–727`. -/
theorem exists_chart_seedFamily_of_supply (X : ChartDispersal A word array E) (p : ℕ)
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ)))
    (P : ℕ → FreePath F) (hP : SeedChartPaths X R T P)
    (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T)) (hSup : Sup.path = P) :
    ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (I.evaluation q)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, FollowsFreeRules (I.family.test q).path) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) ∧
      Nonempty (OrdinaryAnchorProfileData I) := by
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
  obtain ⟨T₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  let Th : RateThreshold m := T₀
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hT₀k
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) + 𝔅 / 2 + 1 with hL
  set Lprofile := max L (2 * seedRate 𝒲) with hLprofile
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop Lprofile)
  obtain ⟨Kb, -, hKb⟩ := ordinaryRoom_bounded (𝒲).ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := seedJet_bounds (seedRate 𝒲) (𝔅 / 2 + 1) Kb (seedRate_spec 𝒲).1
    (by linarith) (𝒲).jetOrder
  set qbase := max UC.first q₂
  obtain ⟨Tf0, hthreshold0, hspec0⟩ :
      ∃ Tf0 : ControlledPacketTests F b 𝒲 ℕ,
        Tf0.threshold = Th ∧
        ∀ i, SeedTestSpec X R T UC (i + qbase) (Tf0.test i) := by
    let q₀ := qbase
    have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by omega
    have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
      intro i
      have hi := (le_max_left L (2 * seedRate 𝒲)).trans (hq₂ (i + q₀) (by omega))
      simpa [Hilbert16.FlagPaths.anchorOf] using hi
    have hmem : ∀ i, ∃ t : PacketTest F n b 𝒲,
        SeedTestSpec X R T UC (i + q₀) t := by
      intro i
      have hL' := hlate i
      have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx3 := le_max_left Serr (Real.log 4)
      have hmx4 := le_max_right Serr (Real.log 4)
      have hC0 := UC.constant_positive
      refine exists_seedTest X R T P hP Sup hSup V hVw hVp hVf hVd U UC hUC (i + q₀)
        (hfirst i) ?_ ?_ ?_
      · intro u hu
        exact hSerr u (by linarith)
      · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · calc UC.constant < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    choose t hs using hmem
    have ht := fun i => (hs i).data
    -- uniform jets of the ordinary tests
    have hjet : ∀ i j r, r ≤ (𝒲).jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (t i).ordinary.domain →
        ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
        (0 < r → ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤
          μ.value u) := by
      intro i j r hr u hu
      obtain ⟨-, ⟨-, -, hOd, hOr⟩, -⟩ := ht i
      rw [hOd] at hu
      simp only [Set.mem_setOf_eq, Complex.ofReal_re] at hu
      rw [hOr]
      have hbd := hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j
      have ha := V.same_anchor (i + q₀)
      exact hjets (b j) (T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j) - b j)
        ((seedPaths T).path (i + q₀)).anchor
        (seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
        (div_pos (seedRate_spec 𝒲).1 (by positivity)) le_rfl hbd.2 hbd.1 r u hr
        (by rw [← ha]; linarith [hu.1])
    -- controlled chart backgrounds of the Taylor order
    obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (𝒲).taylorOrder
    have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
    have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
    have hbgdom : ∀ i sign j l, ((t i).geometry.room sign j).domain ⊆
        (VT.background (i + q₀) sign j l).domain := by
      intro i sign j l z hz
      obtain ⟨-, -, -, -, hbr, -⟩ := ht i
      have h2 := VT.background_domain (i + q₀) ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i)))) sign j l
      rw [hVTV, hVTw'] at h2
      exact h2 (hbr sign j hz)
    have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
        (fun z => ((t i).geometry.determination sign j).background z l)
        ((t i).geometry.room sign j).domain := by
      intro i sign j l z hz
      obtain ⟨-, -, -, -, hbr, hbgv, -⟩ := ht i
      have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
          ((VT.path (i + q₀)).anchor - 𝔅) := by
        rw [hVTV, hVTw']; exact hbr sign j hz
      have h3 : (VT.background (i + q₀) sign j l).value z =
          (VT.determination (i + q₀) sign j).background z l :=
        VT.current_background _ ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i)))) sign j l hr
      show (VT.background (i + q₀) sign j l).value z =
        ((t i).geometry.determination sign j).background z l
      rw [h3, hbgv sign j z hz l, hVTd]
      rfl
    have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
        ((t i).path.referenceBackground u l : ℂ) := by
      intro i sign j l u
      obtain ⟨hpath, -⟩ := ht i
      rw [VT.real_background, hVTV, hpath.2.2.2.2]
    -- individual return of the ordinary tests
    have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
        (t i).ordinary.real_reference u ∈ W' := by
      intro W' hW' hb i
      obtain ⟨-, ⟨-, -, -, hOr⟩, -⟩ := ht i
      set δ := seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|) with hδ
      set a₀ := ((seedPaths T).path (i + q₀)).anchor with ha₀
      have hδ0 : 0 < δ := div_pos (seedRate_spec 𝒲).1 (by positivity)
      have hlim : Tendsto (fun u => (t i).ordinary.real_reference u) atTop (𝓝 b) := by
        rw [hOr]
        refine tendsto_pi_nhds.2 fun j => ?_
        have h0 : Tendsto (fun u : ℝ => u - a₀) atTop atTop := by
          simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a₀) tendsto_id
        have h1 : Tendsto (fun u : ℝ => -(δ * (u - a₀)) ^ 2) atTop atBot :=
          tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp
            (h0.const_mul_atTop hδ0))
        have h2 := Real.tendsto_exp_atBot.comp h1
        have h3 := (tendsto_const_nhds (x := b j)).add
          ((tendsto_const_nhds (x := T.point ((seedPaths T).subsequence (i + q₀))
            (Fin.castAdd k j) - b j)).mul h2)
        simpa using h3
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
      exact ⟨S, hS⟩
    let Tf : ControlledPacketTests F b 𝒲 ℕ :=
      { test := t
        startFloor := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((𝒲).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).startFloor
        start_floor := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((𝒲).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).start_floor
        polylogBound := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((𝒲).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).polylogBound
        polylog_bound := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((𝒲).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).polylog_bound
        bufferBound := max UC.bufferPower 6
        buffer_bound := fun i => (ht i).2.2.2.1.2.2.2.2.1
        free_rules := fun i => (ht i).2.2.2.2.2.2.2.2.1
        cap_control := FamilyCapControl.of_variation T.flag_saturated V t (fun i => i + q₀)
          (fun i => (ht i).1.2.2.1) (fun i => (ht i).1.2.1) (by
            change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
            linarith only [(X.plan R).working.backstep_nonnegative])
        ordinary_forward_strip := fun i z hz _ hw => by
          have hstart := (ht i).2.2.2.1.1
          have hdom := (ht i).2.1.2.2.1
          have hwidth := (ht i).2.2.2.2.2.2.2.2.2.1
          rw [hstart] at hz
          rw [hwidth] at hw
          rw [hdom]
          exact ⟨by linarith, hw⟩
        ordinary_room_width := fun i sign j z hz => by
          have hdom := (ht i).2.1.2.2.1
          have hwidth := (ht i).2.2.2.2.2.2.2.2.2.1
          have hz' := ((t i).room_ordinary_range hz).1
          rw [hdom] at hz'
          rw [hwidth]
          exact hz'.2
        anchorFloor := -L
        anchor_floor := fun i => by
          rw [neg_neg, (ht i).1.2.1]
          exact hlate i
        commonBound := max (max Mj UC.constant) VT.constant
        commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
        smallJets := fun _ => μ
        threshold := Th
        logarithm_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀l j; exact ⟨e, he, h⟩
        speed_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀s j; exact ⟨e, he, h⟩
        gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀g i j hij; exact ⟨e, he, h⟩
        speed_gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀sg i j hij; exact ⟨e, he, h⟩
        comparisons_diverge := fun i e he => by
          obtain ⟨hpath, -⟩ := ht i
          rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1]
          exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
            (hThk e he)
        ordinary_jet_bound := fun i j r hr u hu _ =>
          ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
        positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
        backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
        background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
        background_value := hbgval
        background_reference := hbgref
        background_bound := fun i sign j l =>
          (VT.background_bound _ _ _ _).trans (le_max_right _ _)
        geometry_bound := fun i => by
          obtain ⟨-, -, -, hgeom, -⟩ := ht i
          exact hgeom.2.1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
        geometry_error := UC.error
        geometry_error_bound := fun i u _ => by
          obtain ⟨-, -, -, hgeom, -⟩ := ht i
          exact hgeom.2.2.1 u
        individual_return := hret
        ordinary_room_growth := OrdinaryRoomGrowth.of_expInterpolant t Th (max UC.bufferPower 6)
          (fun i => (ht i).2.2.2.1.2.2.2.2.1)
          (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
          (fun i => seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
          (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate 𝒲) Kb
          (fun i => div_nonneg (seedRate_spec 𝒲).1.le (by positivity))
          (fun i => div_le_self (seedRate_spec 𝒲).1.le
            (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
          (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
          (fun i => (ht i).2.1.2.2.1.subset.trans fun _ hz => hz.2) (fun i => (ht i).2.1.1)
        ordinary_room_drift := OrdinaryRoomDrift.of_expInterpolant t
          (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
          (fun i => seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
          (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate 𝒲) Kb
          (fun i => div_nonneg (seedRate_spec 𝒲).1.le (by positivity))
          (fun i => div_le_self (seedRate_spec 𝒲).1.le
            (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
          (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
          (fun i => (ht i).2.1.2.2.1.subset.trans fun _ hz => hz.2) (fun i => (ht i).2.1.1)
          (fun i => (ht i).2.1.2.2.2)
        ordinary_derivative_taylor :=
          Hilbert16.TerminalAtlas.InitialChartData.gaussianOrdinaryDerivativeTaylor t
            (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
            (fun i => seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
            (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate 𝒲) Kb
            (fun i => div_nonneg (seedRate_spec 𝒲).1.le (by positivity))
            (fun i => div_le_self (seedRate_spec 𝒲).1.le
              (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
            (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
            (fun i => (ht i).2.1.2.2.1.subset.trans fun _ hz => hz.2) (fun i => (ht i).2.1.1)
            (fun i => (ht i).2.1.2.2.2) _ }
    exact ⟨Tf, rfl, hs⟩
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R Tf0
    (fun i => (hspec0 i).data.2.2.2.2.2.2.2.2.2.2)
  obtain ⟨qlate, hqlate⟩ := seed_tail_ready V T.flag_saturated hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  set q₀ := qlate + qbase
  let Tf := Tf0.reindex (fun i => i + qlate)
  let t := Tf.test
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
    intro i
    have hi := (le_max_left L (2 * seedRate 𝒲)).trans (hq₂ (i + q₀) (by omega))
    simpa [Hilbert16.FlagPaths.anchorOf] using hi
  have hspec : ∀ i, SeedTestSpec X R T UC (i + q₀) (t i) := by
    intro i
    simpa only [t, Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc] using hspec0 (i + qlate)
  have hThk : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1 := by
    intro e he
    change e ∈ Tf0.threshold.comparisons at he
    rw [hthreshold0] at he
    exact hT₀k e he
  have hEv : ∀ i, ∃ Ev : PacketEvaluation X.core (t i),
      Ev.lift = (fun _ j => flagBandLift (t i).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev ∧ Ev.coverageThreshold = Hc := by
    intro i
    obtain ⟨_, _, _, _, _, _, _, hsup, _⟩ := (hspec i).data
    obtain ⟨_, _, Cx, hdet⟩ := hsup
    refine exists_chartEvaluation_with_threshold X (X.ordinary_chart R) (t i) Cx.region_open Cx.analytic
      Cx.smallest_free hdet (hspec i).log_region Hc (hHc (i + qlate)) ?_
    intro sign j z hz e he
    have hpath := (hspec i).data.1
    rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1]
    refine hqlate (i + q₀) (by omega) z.re ?_ e he
    have hre := hz.1
    rw [(t i).geometry.common_start sign j, (hspec i).data.2.2.2.1.1] at hre
    change (V.path (i + q₀)).anchor - 𝔅 < z.re
    linarith
  choose Ev hEvl hEvc hEvH using hEv
  have ht : ∀ i,
      ((t i).path.start = (V.path (i + q₀)).anchor - (𝒲).backstep ∧
        (t i).path.anchor = (V.path (i + q₀)).anchor ∧ (t i).path.freeLog = (V.path (i + q₀)).freeLog ∧
        (t i).path.referenceLog = (V.path (i + q₀)).referenceLog ∧
        (t i).path.referenceBackground = (V.path (i + q₀)).referenceBackground) ∧
      ((t i).ordinary.value = seedOrdinary T (i + q₀) ∧
        (t i).ordinary.start = (V.path (i + q₀)).anchor - (𝒲).backstep - 1 ∧
        (t i).ordinary.domain = {z | (V.path (i + q₀)).anchor - (𝒲).backstep - 1 < z.re ∧ |z.im| < 1} ∧
        (t i).ordinary.real_reference = fun u j => b j +
          (T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j) - b j) *
            Real.exp (-(seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|) *
              (u - ((seedPaths T).path (i + q₀)).anchor)) ^ 2)) ∧
      (t i).workingAnchor = (V.path (i + q₀)).anchor ∧
      ((t i).geometry.commonStart = (V.path (i + q₀)).anchor - (𝒲).backstep ∧
        (t i).geometry.constant ≤ UC.constant ∧ (∀ u, (t i).geometry.error.value u ≤ UC.error.value u) ∧
        (t i).geometry.polylogPower ≤ UC.polylogPower ∧
        (t i).geometry.bufferPower ≤ max UC.bufferPower 6 ∧
        (t i).geometry.sideWeight =
          max (𝒲).minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F) ∧
        ∀ j, (t i).geometry.epsilon j = seedCeiling 𝒲 j) ∧
      (∀ sign j, ((t i).geometry.room sign j).domain ⊆
        angularRange (V.path (i + q₀)) j V.width ((V.path (i + q₀)).anchor - 𝔅)) ∧
      (∀ sign j z, z ∈ ((t i).geometry.room sign j).domain → ∀ l,
        ((t i).geometry.determination sign j).background z l =
          E.background (seedOrdinary T (i + q₀) z) l) ∧
      (∀ sign, ((V.path (i + q₀)).anchor : ℂ) ∈ ((t i).geometry.room sign T.firstBand).domain) ∧
      (Ev i).lift = (fun _ j => flagBandLift (t i).path j) ∧
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (Ev i) ∧ SuppliedTest E (t i) (Ev i).lift ∧
      FollowsFreeRules (t i).path ∧ (t i).ordinary.halfWidth = 1 ∧ ChartTestRooms E (t i) := by
    intro i
    obtain ⟨hpath, hord, hwork, hgeom, hbroad, hbg, hanchor, hsup, hfree, hwidth, hrooms⟩ :=
      (hspec i).data
    exact ⟨hpath, hord, hwork, hgeom, hbroad, hbg, hanchor, hEvl i, hEvc i,
      by rw [hEvl i]; exact hsup, hfree, hwidth, hrooms⟩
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
      comparisons := by
        intro e he
        rw [X.plan_comparisons R] at he
        cases he
      coverage := by
        refine ⟨Hc, ?_, ?_⟩
        · intro e he
          rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
          · rw [hj]
            obtain ⟨v, hv, heq⟩ := Tf.logarithm_comparisons j
            exact ⟨v, hv, heq.symm⟩
          · rw [hj]
            obtain ⟨v, hv, heq⟩ := Tf.gap_comparisons i j hij
            exact ⟨v, hv, heq.symm⟩
        · intro i z hw
          rw [← hEvH i] at hw
          refine ⟨?_, ?_⟩
          · intro sign α hd
            rcases hd with ⟨j, v, rfl, hl, hz⟩ | ⟨v, hv, hb, rfl, rfl, ho, hz⟩
            · exact (Ev i).requested_band sign j v hl ⟨hz, hw⟩
            · have h := (Ev i).requested_domains v hv ho
              simp only [hb] at h
              exact h ⟨hz, hw⟩
          · intro v hv l hb ho hz
            have h := (Ev i).requested_domains v hv ho
            simp only [hb] at h
            exact h ⟨hz, hw⟩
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
        rw [if_pos T.firstBand_zero]
        rfl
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
      simpa [Hilbert16.FlagPaths.anchorOf, V.same_anchor] using
        (le_max_right L (2 * seedRate 𝒲)).trans (hq₂ (i + q₀) (by omega))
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
      obtain ⟨-, -, -, hgeom, -, -, -, -, -, -, -⟩ := ht i
      have hre : (t i).geometry.commonStart < z.re := by
        have hh := hz.1; rw [(t i).geometry.common_start sign j] at hh; exact hh
      have hw := (t i).geometry.angular_width sign j z hz
      have hr := exp_le_rate (t i).geometry sign j hre
      have hpos : 0 < Real.exp z.re := Real.exp_pos _
      have hlower : Real.log (UC.constant + 1) + 1 < z.re := by
        have ha := hlate i
        rw [V.same_anchor] at ha
        rw [hgeom.1, V.same_anchor] at hre
        rw [hL] at ha
        linarith [le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))]
      have hc : (t i).geometry.constant < Real.exp z.re := by
        calc
          (t i).geometry.constant ≤ UC.constant := hgeom.2.1
          _ < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) :=
            (Real.exp_log (by linarith [UC.constant_positive])).symm
          _ ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith)
      calc
        |z.im| ≤ (t i).geometry.constant / (t i).path.rate j z.re := hw
        _ ≤ (t i).geometry.constant / Real.exp z.re :=
          div_le_div_of_nonneg_left (le_of_lt (t i).geometry.constant_positive) hpos hr
        _ < 1 := (div_lt_one hpos).2 hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨_, _, _, _, _, _, _, _, _, hsup, _⟩ := ht i
      exact hsup
    · intro i
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hfree, _⟩ := ht i
      exact hfree
    · intro i
      exact (ht i).2.2.2.2.2.2.2.2.2.2.2.2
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

end Hilbert16.OneRateLayers.PathSupply
