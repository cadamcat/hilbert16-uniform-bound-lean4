import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeGeometrySpec
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbePaths
/-! # Actual exponential probe tests with chart cuts and retained contexts -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private AimedContours.dominanceWeight probeCeiling probeOrdinary probeMemberRate probeCenter
  angularGeometry_exists_chartCut_real angularGeometry_exists_chartCut_real_at chartRooms_logRegion_of exists_probeContext
  exists_probeInterpolant_test_at exp_le_rate probeInterpolant probeMemberRate_le
  probeMemberRate_mul_backstep_le probeMemberRate_pos probeRate probeRate_compact
  probeSupply_followsFreeRules
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- Choose a probe test and all geometry used by the probe family constructors
before choosing coverage for the resulting controlled family.
Source: 02-flags.tex:288–336,412–428; 03-separation.tex:911–919,1335–1392;
04-calculus.tex:704–790. -/
theorem exists_probeTest_geometry
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V (R.jetOrder + R.taylorOrder))
    (UC : UniformContourConstruction U R.minimumSideWeight 2
      (probeCeiling R))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep R / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max R.minimumSideWeight (AimedContours.dominanceWeight F))
    (q : ℕ) (h : UC.first ≤ q)
    (herr : ∀ u, (V.path q).anchor - seedBackstep R / 2 < u →
      UC.error.value u < 1 / 4)
    (hexp : 4 ≤ Real.exp ((V.path q).anchor - seedBackstep R / 2))
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep R / 2))
    :
    ∃ t : PacketTest F n b R,
      ProbeGeometrySpec R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - R.backstep)
        (hsa' : (V.path q).anchor - R.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - R.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
  classical
  have hB0 : 0 < seedBackstep R := seedBackstep_pos R
  have hB2 : seedBackstep R / 2 = R.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := R.backstep_nonnegative
  set s := (V.path q).anchor - R.backstep with hs_def
  have hs : (V.path q).start ≤ s := by have := V.backstep q; linarith
  have hsa : s < (V.path q).anchor := by
    have := R.backstep_positive; linarith
  have hs0s : (V.path q).anchor - seedBackstep R / 2 ≤ s := by linarith
  let CC := UC.construction q h
  have hG₀s : CC.geometry.commonStart ≤ s := by rw [(hUC q h).1]; exact hs0s
  have hG₀w : CC.geometry.sideWeight =
      max R.minimumSideWeight (AimedContours.dominanceWeight F) := (hUC q h).2
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low, _⟩ := angularGeometry_exists_chartCut_real_at CC.geometry s hG₀s
  have hsG₁ : s ≤ G₁.commonStart := le_of_eq hG₁s.symm
  let P' := FreePath.withStart (V.path q) s hs hsa
  let G : AngularGeometry P' := AngularGeometry.withStart G₁ hs hsa hsG₁
  have hGcs : G.commonStart = s := by change G₁.commonStart = s; exact hG₁s
  have hG₁det : ∀ sign j, G₁.determination sign j = chartDetermination E (V.path q)
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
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
      _ < 1 := (div_lt_one hpos).mpr
        (hGc.trans_lt (hthin.trans_le ((Real.exp_le_exp.mpr hs0s).trans hexpre)))
  set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
  set δ := probeMemberRate R X₀ q
  obtain ⟨_, _, _, -, hKL, hKv⟩ := probeRate_compact R
  have hBeff0 : 0 ≤ seedBackstep R + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδpos : 0 < δ := probeMemberRate_pos R X₀ q
  have hδle : δ ≤ probeRate R := probeMemberRate_le R X₀ q
  have hδB : δ * (seedBackstep R + 2 + (q : ℝ)) ≤ probeRate R :=
    probeMemberRate_mul_backstep_le R X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ R.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_probeInterpolant_test_at b x hδpos
    (probeCenter X₀ q) R.jetOrder (s - 1)
  have hOf : O.value = probeOrdinary T σ₀ X₀ q := hOv
  let t : PacketTest F n b R :=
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
        refine hKL (hKv x hxs δ (probeCenter X₀ q)
          (seedBackstep R + 2 + (q : ℝ))
          hδpos hδle hBeff0 hδB z ?_ him.le)
        have hanch : (V.path q).anchor = (X₀.path q).anchor := V.same_anchor q
        dsimp [probeCenter, s] at hre ⊢
        rw [hanch] at hre
        linarith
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
  have hdomX : (V.path q).domain = (X₀.path q).domain := by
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
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (probeOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_probeContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = probeCeiling R j := by
    intro j
    change G₁.epsilon j = _
    rw [hG₁e]
    exact CC.epsilon_eq j (min_le_right _ _)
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
  have hfree_rules : FollowsFreeRules t.path := by
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact probeSupply_followsFreeRules hX₀_glob Sup q
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar
  have hdetAll : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic :=
    fun sign j => by
      rw [hchart]
      exact hdet' sign j
  exact ⟨t, {
    path_start := rfl
    path_anchor := rfl
    path_freeLog := rfl
    path_referenceLog := rfl
    path_referenceBackground := rfl
    ord_value := hOf
    ord_start := by rw [hOs]
    ord_halfWidth := hOw
    ord_domain := hOd
    ord_real_ref := hOr
    workingAnchor_eq := rfl
    geom_commonStart := hGcs
    geom_constant := hGc
    geom_error := fun u => by change G₁.error.value u ≤ _; rw [hG₁err]; exact UC.error_bound q h u
    geom_polylog := by change G₁.polylogPower ≤ _; rw [hG₁pl]; exact UC.polylog_bound q h
    geom_buffer := by change G₁.bufferPower ≤ _; rw [hG₁b]; exact max_le_max (UC.buffer_bound q h) le_rfl
    geom_sideWeight := by change G₁.sideWeight = _; rw [hG₁w]; exact hG₀w
    geom_epsilon := heps
    room_broad := fun sign j z hz => CC.broad_range sign j ((hG₁r sign j).2 hz)
    det_background := fun sign j z _ l => by
      change (G.determination sign j).background z l = _
      rw [hGdet]
      rfl
    supplied_test := hsupplied
    follows_free := hfree_rules
    rooms := hrooms }, hlog, ⟨hs, hsa, rfl⟩, ⟨Cx, hCxreg, hdetAll⟩⟩


end Hilbert16.TerminalAtlas.InitialChartData
