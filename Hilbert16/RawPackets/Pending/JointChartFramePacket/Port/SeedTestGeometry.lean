import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCutReal
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
/-! # Seed test geometry before chart coverage -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}


set_option hygiene false in
/-- The working request of a planned request (local notation). -/
local notation "𝒲" => (X.plan R).working

set_option hygiene false in
/-- The seed backstep of the working request (local notation). -/
local notation "𝔅" => seedBackstep (X.plan R).working


/-- Construct the seed test, chart rooms and retained path data before choosing a chart coverage
threshold. No packet evaluation or raw coverage witness is selected.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–88,704–794`. -/
theorem exists_seedTest_geometry (X : FrameDispersal E) (R : PacketRequest m n k b)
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
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2)) :
    ∃ t : PacketTest F n b (X.plan R).working,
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
      FollowsFreeRules t.path ∧ t.ordinary.halfWidth = 1 ∧ ChartTestRooms E t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) := by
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
  refine ⟨t, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨hOf, by rw [hOs], hOd, hOr⟩, rfl,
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
    refine ⟨hsupplied, ?_, hOw, hrooms, hlog⟩
    have hseed : FollowsFreeRules (Sup.path q) :=
      chartVariationSupply_followsFreeRules E T Sup q
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact hseed
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar

end Hilbert16.RawPackets.FramePathSupply
