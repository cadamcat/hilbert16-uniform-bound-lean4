import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.FlagPaths.VariationCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomDrift
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedPaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedTestGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # A controlled aimed family with exact path and context provenance -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private AimedContours.dominanceWeight aimedCeiling aimedOrdinary
  StandardKind exists_standardThreshold seedJet_bounds_aimed
  ordinaryRoom_bounded aimedRate aimedCenter aimedRate_pos aimedRate_le
  aimed_tail_ready norm_deriv_expInterpolant_le roomGrowth_of_derivBound
  rateExpression_eval_eq_of_referenceLog standardKind_diverges
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

/-- The controlled aimed family retains side power two on every chosen
test. Source: 02-flags.tex:602 to 619; 03-separation.tex:91 to 112 and 1335–1392. -/
theorem exists_aimedControlledFamily_geometry_sidePower
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : AimedChartPaths R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (hJ : 1 ≤ J) (V : ControlledPathVariations X₀ J) (hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (aimedOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V (R.jetOrder + R.taylorOrder))
    (UC : UniformContourConstruction U R.minimumSideWeight 2
      (aimedCeiling R))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep R / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max R.minimumSideWeight (AimedContours.dominanceWeight F))
    : ∃ (q₀ : ℕ) (Tf : ControlledPacketTests F b R ℕ),
      UC.first ≤ q₀ ∧
      (∀ e ∈ Tf.threshold.comparisons, StandardKind e.1) ∧
      Tf.UniformForwardThresholds ∧
      (∀ i,
        let q := i + q₀
        let t := Tf.test i
        t.geometry.sidePower = 2 ∧ AimedGeometrySpec R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - R.backstep)
        (hsa' : (V.path q).anchor - R.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - R.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := by
  classical
  have hbs : 0 ≤ R.backstep := R.backstep_nonnegative
  obtain ⟨T₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) + seedBackstep R / 2 + 1 with hL
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  set q₀ := max UC.first q₂ with hq₀
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
    intro i
    simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
  have hLle : ∀ i,
      max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) ≤
        (V.path (i + q₀)).anchor - seedBackstep R / 2 - 1 := by
    intro i
    have h := hlate i
    rw [hL] at h
    linarith
  have herr : ∀ i u, (V.path (i + q₀)).anchor - seedBackstep R / 2 < u → UC.error.value u < 1 / 4 := by
    intro i u hu
    have hS : Serr ≤ (V.path (i + q₀)).anchor - seedBackstep R / 2 - 1 :=
      le_trans (le_trans (le_max_left Serr (Real.log 4)) (le_max_left _ _)) (hLle i)
    exact hSerr u (by linarith)
  have hexp : ∀ i, 4 ≤ Real.exp ((V.path (i + q₀)).anchor - seedBackstep R / 2) := by
    intro i
    have hlog4 : Real.log 4 ≤ (V.path (i + q₀)).anchor - seedBackstep R / 2 := by
      have h1 := le_trans (le_max_right Serr (Real.log 4))
        (le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1)))
      linarith [hLle i, h1]
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog4
  have hthin : ∀ i, UC.constant < Real.exp ((V.path (i + q₀)).anchor - seedBackstep R / 2) := by
    intro i
    have hC0 := UC.constant_positive
    have hlogC : Real.log (UC.constant + 1) ≤ (V.path (i + q₀)).anchor - seedBackstep R / 2 := by
      linarith [hLle i, le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))]
    calc UC.constant < UC.constant + 1 := by linarith
      _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 hlogC
  have hmem (i : ℕ) :=
    exists_aimedTest_geometry_sidePower R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup V hVw hVp hVf hVd U UC hUC
      (i + q₀) (hfirst i) (herr i) (hexp i) (hthin i)
  choose t sidePower ht using hmem
  have hspec (i : ℕ) := (ht i).1
  -- uniform jets of the aimed ordinary tests on the whole real line
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded R.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := seedJet_bounds_aimed (seedRate R) Kb
    (seedRate_spec R).1 R.jetOrder
  have hjet : ∀ i j r, r ≤ R.jetOrder → ∀ u : ℝ,
      ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
      (0 < r → ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤
        μ.value u) := by
    intro i j r hr u
    rw [(hspec i).ord_real_ref]
    have hbd := hKb _ (T.ordinary_range (σ₀ (i + q₀))) j
    exact hjets (b j) (T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
      (aimedCenter X₀ (i + q₀)) (aimedRate R X₀ (i + q₀))
      (aimedRate_pos R X₀ (i + q₀)) le_rfl hbd.2 hbd.1 r u hr
  -- controlled chart backgrounds of the Taylor order, on the supplied paths
  obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations R.taylorOrder
  have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
  have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
  have hbgdom : ∀ i sign j l, ((t i).geometry.room sign j).domain ⊆
      (VT.background (i + q₀) sign j l).domain := by
    intro i sign j l z hz
    have h2 := VT.background_domain (i + q₀)
      ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
      sign j l
    rw [hVTV, hVTw'] at h2
    exact h2 ((hspec i).room_broad sign j hz)
  have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
      (fun z => ((t i).geometry.determination sign j).background z l)
      ((t i).geometry.room sign j).domain := by
    intro i sign j l z hz
    have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
        ((VT.path (i + q₀)).anchor - seedBackstep R) := by
      rw [hVTV, hVTw']; exact (hspec i).room_broad sign j hz
    have h3 : (VT.background (i + q₀) sign j l).value z =
        (VT.determination (i + q₀) sign j).background z l :=
      VT.current_background _
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l hr
    show (VT.background (i + q₀) sign j l).value z =
      ((t i).geometry.determination sign j).background z l
    rw [h3, (hspec i).det_background sign j z hz l, hVTd]
    rfl
  have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
      ((t i).path.referenceBackground u l : ℂ) := by
    intro i sign j l u
    rw [VT.real_background, hVTV, (hspec i).path_referenceBackground]
  -- individual return of the ordinary tests
  have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
      (t i).ordinary.real_reference u ∈ W' := by
    intro W' hW' hb i
    set δ := aimedRate R X₀ (i + q₀)
    set τ := aimedCenter X₀ (i + q₀)
    have hδ0 : 0 < δ := aimedRate_pos R X₀ (i + q₀)
    have hlim : Tendsto (fun u => (t i).ordinary.real_reference u) atTop (𝓝 b) := by
      rw [(hspec i).ord_real_ref]
      refine tendsto_pi_nhds.2 fun j => ?_
      have h0 : Tendsto (fun u : ℝ => u - τ) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-τ) tendsto_id
      have h1 : Tendsto (fun u : ℝ => -(δ * (u - τ)) ^ 2) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp
          (h0.const_mul_atTop hδ0))
      have h2 := Real.tendsto_exp_atBot.comp h1
      have h3 := (tendsto_const_nhds (x := b j)).add
        ((tendsto_const_nhds (x := T.point (σ₀ (i + q₀))
          (Fin.castAdd k j) - b j)).mul h2)
      simpa using h3
    obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
    exact ⟨S, hS⟩
  have hCd0 : 0 ≤ 2 * max Kb 0 * Real.exp (seedRate R ^ 2) * (1 + seedRate R) := by
    have he : 0 < Real.exp (seedRate R ^ 2) := Real.exp_pos _
    have hK : 0 ≤ max Kb 0 := le_max_right _ _
    have h1 : 0 ≤ 2 * max Kb 0 := by linarith
    exact mul_nonneg (mul_nonneg h1 he.le) (by linarith [(seedRate_spec R).1])
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℝ, Dc = 2 * max Kb 0 * Real.exp (seedRate R ^ 2) *
      (1 + seedRate R) * seedRate R := ⟨_, rfl⟩
  have hroomD : ∀ (i : ℕ) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((t i).geometry.room sign j).domain → ‖deriv (t i).ordinary.value z‖ ≤ Dc := by
    intro i sign j z hz
    have hz' := ((t i).room_ordinary_range hz).1
    rw [(hspec i).ord_domain] at hz'
    have hbd : ‖deriv (t i).ordinary.value z‖ ≤
        (2 * max Kb 0 * Real.exp (seedRate R ^ 2) * (1 + seedRate R)) *
          aimedRate R X₀ (i + q₀) := by
      rw [(hspec i).ord_value]
      exact norm_deriv_expInterpolant_le b
        (fun j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j))
        (aimedRate_pos R X₀ (i + q₀)) (aimedRate_le R X₀ (i + q₀))
        (fun j => (hKb _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
        (aimedCenter X₀ (i + q₀)) hz'
    have hle : (2 * max Kb 0 * Real.exp (seedRate R ^ 2) * (1 + seedRate R)) *
        aimedRate R X₀ (i + q₀) ≤ Dc := by
      rw [hDc]
      exact mul_le_mul_of_nonneg_left (aimedRate_le R X₀ (i + q₀)) hCd0
    exact hbd.trans hle
  let Tf : ControlledPacketTests F b R ℕ :=
    { test := t
      ordinary_forward_strip := fun i z _ _ hw => by
        rw [(hspec i).ord_halfWidth] at hw
        rw [(hspec i).ord_domain]
        exact hw
      ordinary_room_width := fun i sign j z hz => by
        have hz' := ((t i).room_ordinary_range hz).1
        rw [(hspec i).ord_domain] at hz'
        rw [(hspec i).ord_halfWidth]
        exact hz'
      startFloor := seedBackstep R / 2
      start_floor := fun i sign j _ => by
        rw [(t i).geometry.common_start sign j, (hspec i).geom_commonStart, (hspec i).path_anchor]
        unfold seedBackstep; linarith [R.backstep_positive]
      anchorFloor := -L
      anchor_floor := fun i => by
        rw [neg_neg, (hspec i).path_anchor]
        exact hlate i
      polylogBound := UC.polylogPower
      polylog_bound := fun i => (hspec i).geom_polylog
      bufferBound := max UC.bufferPower 6
      buffer_bound := fun i => (hspec i).geom_buffer
      free_rules := fun i => (hspec i).follows_free
      cap_control := FamilyCapControl.of_variation hA' V t (fun i => i + q₀)
        (fun i => (hspec i).path_freeLog) (fun i => (hspec i).path_anchor) (by
          change R.backstep ≤ 2 * (R.backstep + 3)
          linarith only [R.backstep_nonnegative])
      commonBound := max (max Mj UC.constant) VT.constant
      commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
      smallJets := fun _ => μ
      threshold := T₀
      logarithm_comparisons := hT₀l
      speed_comparisons := hT₀s
      gap_comparisons := hT₀g
      speed_gap_comparisons := hT₀sg
      comparisons_diverge := fun i e he => by
        rw [rateExpression_eval_eq_of_referenceLog (hspec i).path_referenceLog (hspec i).path_anchor]
        exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
          (hT₀k e he)
      ordinary_jet_bound := fun i j r hr u _ _ =>
        ((hjet i j r hr u).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      positive_jet_small := fun _ i j r hr0 hr u _ _ _ => (hjet i j r hr u).2 hr0
      backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
      background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
      background_value := hbgval
      background_reference := hbgref
      background_bound := fun _ _ _ _ =>
        (VT.background_bound _ _ _ _).trans (le_max_right _ _)
      geometry_bound := fun i =>
        (hspec i).geom_constant.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      geometry_error := UC.error
      geometry_error_bound := fun i u _ => (hspec i).geom_error u
      individual_return := hret
      ordinary_room_growth := roomGrowth_of_derivBound t T₀ (max UC.bufferPower 6)
        (fun i => (hspec i).geom_buffer) Dc hroomD
      ordinary_room_drift := OrdinaryRoomDrift.of_expInterpolant t
        (fun i j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j))
        (fun i => aimedRate R X₀ (i + q₀)) (fun i => aimedCenter X₀ (i + q₀))
        (seedRate R) Kb (fun i => (aimedRate_pos R X₀ (i + q₀)).le)
        (fun i => aimedRate_le R X₀ (i + q₀))
        (fun i j => (hKb _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
        (fun i => (hspec i).ord_domain.subset) (fun i => (hspec i).ord_value)
        (fun i => (hspec i).ord_real_ref)
      ordinary_derivative_taylor :=
        Hilbert16.TerminalAtlas.InitialChartData.gaussianOrdinaryDerivativeTaylor t
          (fun i j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j))
          (fun i => aimedRate R X₀ (i + q₀)) (fun i => aimedCenter X₀ (i + q₀))
          (seedRate R) Kb (fun i => (aimedRate_pos R X₀ (i + q₀)).le)
          (fun i => aimedRate_le R X₀ (i + q₀))
          (fun i j => (hKb _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
          (fun i => (hspec i).ord_domain.subset) (fun i => (hspec i).ord_value)
          (fun i => (hspec i).ord_real_ref) _ }
  have hforward : Tf.UniformForwardThresholds := by
    intro H hH bk hbk
    have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
      intro e he
      obtain ⟨t', ht', heq⟩ := hH e he
      rw [heq]
      exact hT₀k t' ht'
    obtain ⟨q₃, hq₃⟩ := aimed_tail_ready V hA' hJ H hHk
    refine ⟨q₃, fun i hi u hu e he => ?_⟩
    change (t i).workingAnchor - bk ≤ u at hu
    change e.2 ≤ e.1.eval (t i).path u
    rw [rateExpression_eval_eq_of_referenceLog (hspec i).path_referenceLog (hspec i).path_anchor]
    rw [(hspec i).workingAnchor_eq] at hu
    exact hq₃ (i + q₀) (by omega) u (by
      change (V.path (i + q₀)).anchor - seedBackstep R < u
      have htwice : seedBackstep R = 2 * (R.backstep + 3) := by unfold seedBackstep; ring
      have hbig : bk < seedBackstep R := by linarith [htwice, hbk, hbs]
      linarith [hbig, hu]) e he
  refine ⟨q₀, Tf, le_max_left _ _, fun e he => hT₀k e he, hforward, ?_⟩
  intro i
  exact ⟨sidePower i, ht i⟩

/-- The actual aimed tests form a controlled family before choosing coverage
or packet evaluations, while retaining their full original geometry.
Source: 02-flags.tex:288 to 336, 429–487; 03-separation.tex:91 to 112, 1335–1392;
04-calculus.tex:46 to 88, 704–790. -/
theorem exists_aimedControlledFamily_geometry
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : AimedChartPaths R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (hJ : 1 ≤ J) (V : ControlledPathVariations X₀ J) (hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (aimedOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V (R.jetOrder + R.taylorOrder))
    (UC : UniformContourConstruction U R.minimumSideWeight 2
      (aimedCeiling R))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep R / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max R.minimumSideWeight (AimedContours.dominanceWeight F))
    : ∃ (q₀ : ℕ) (Tf : ControlledPacketTests F b R ℕ),
      UC.first ≤ q₀ ∧
      (∀ e ∈ Tf.threshold.comparisons, StandardKind e.1) ∧
      Tf.UniformForwardThresholds ∧
      (∀ i,
        let q := i + q₀
        let t := Tf.test i
        AimedGeometrySpec R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - R.backstep)
        (hsa' : (V.path q).anchor - R.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - R.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := by
  obtain ⟨q₀, Tf, first, kind, forward, geometry⟩ :=
    exists_aimedControlledFamily_geometry_sidePower R T σ₀ hA' X₀ hX₀_glob
      P hP Sup hSup hJ V hVw hVp hVf hVd U UC hUC
  exact ⟨q₀, Tf, first, kind, forward, fun i => (geometry i).2⟩

end Hilbert16.TerminalAtlas.InitialChartData
