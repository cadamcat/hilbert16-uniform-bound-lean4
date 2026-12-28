import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.FlagPaths.VariationCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomDrift
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.KindDiverges
import Hilbert16.OneRateLayers.PathSupply.Pending.KindTail
import Hilbert16.OneRateLayers.PathSupply.Pending.OrdinaryRoomBound
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedJets
import Hilbert16.OneRateLayers.PathSupply.Pending.StandardThreshold
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedTestGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # Controlled seed families before chart coverage -/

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

/- Proof sketch. Choose a geometric tail from the contour error and the lower
anchor bounds. Apply exists_seedTest_geometry at each index. Assemble the
Gaussian jet bounds, Taylor-order background controls, return, room growth
and drift as in exists_chart_seedFamily_of_supply, using only the standard
threshold. Its standard comparisons give far anchors and uniform forward
thresholds by seed_tail_ready. No coverage or evaluation is selected.
Source: 03-separation.tex:78–112,1335–1374; 04-calculus.tex:46–88,704–794. -/
/-- The actual seed tests form one controlled family before a raw coverage
threshold is chosen. The original paths, ordinary functions, chart rooms,
anchor data and supplied chart context are retained on one common tail.
Source: 03-separation.tex:78–112,1335–1374; 04-calculus.tex:46–88,704–794. -/
theorem exists_seedControlledFamily_geometry (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P)
    (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T)) (hSup : Sup.path = P)
    {J : ℕ} (hJ : 1 ≤ J) (V : ControlledPathVariations (seedPaths T) J) (hVw : V.width = Sup.width)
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
    : ∃ (q₀ : ℕ) (Tf : ControlledPacketTests F b (X.plan R).working ℕ),
      UC.first ≤ q₀ ∧
      (∀ i, 2 * seedRate (X.plan R).working ≤ (V.path (i + q₀)).anchor) ∧
      (∀ e ∈ Tf.threshold.comparisons, StandardKind e.1) ∧
      (∀ e ∈ Tf.threshold.comparisons,
        Tendsto (fun i => e.1.eval (Tf.test i).path (Tf.test i).workingAnchor) atTop atTop) ∧
      Tf.UniformForwardThresholds ∧
      (∀ i,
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
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)) := by
  classical
  have hB0 : 0 < 𝔅 := seedBackstep_pos 𝒲
  have hB2 : 𝔅 / 2 = (𝒲).backstep + 3 := by unfold seedBackstep; ring
  have hbs : 0 ≤ (𝒲).backstep := (𝒲).backstep_nonnegative
  obtain ⟨T₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  obtain ⟨Kb, -, hKb⟩ := ordinaryRoom_bounded (𝒲).ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := seedJet_bounds (seedRate 𝒲) (𝔅 / 2 + 1) Kb (seedRate_spec 𝒲).1
    (by linarith) (𝒲).jetOrder
  obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (𝒲).taylorOrder
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) + 𝔅 / 2 + 1 with hL
  set Lprofile := max L (2 * seedRate 𝒲) with hLprofile
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop Lprofile)
  set q₀ := max UC.first q₂ with hq₀
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by omega
  have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
    intro i
    have hi := (le_max_left L (2 * seedRate 𝒲)).trans (hq₂ (i + q₀) (by omega))
    simpa [Hilbert16.FlagPaths.anchorOf] using hi
  have hanchor : ∀ i, 2 * seedRate 𝒲 ≤ (V.path (i + q₀)).anchor := by
    intro i
    have hi := (le_max_right L (2 * seedRate 𝒲)).trans (hq₂ (i + q₀) (by omega))
    simpa [Hilbert16.FlagPaths.anchorOf] using hi
  have hLle : ∀ i,
      max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) ≤
        (V.path (i + q₀)).anchor - 𝔅 / 2 - 1 := by
    intro i
    have h := hlate i
    rw [hL] at h
    linarith
  have herr : ∀ i u, (V.path (i + q₀)).anchor - 𝔅 / 2 < u → UC.error.value u < 1 / 4 := by
    intro i u hu
    have hS : Serr ≤ (V.path (i + q₀)).anchor - 𝔅 / 2 - 1 :=
      le_trans (le_trans (le_max_left Serr (Real.log 4)) (le_max_left _ _)) (hLle i)
    exact hSerr u (by linarith)
  have hexp : ∀ i, 4 ≤ Real.exp ((V.path (i + q₀)).anchor - 𝔅 / 2) := by
    intro i
    have hlog4 : Real.log 4 ≤ (V.path (i + q₀)).anchor - 𝔅 / 2 := by
      have h1 := le_trans (le_max_right Serr (Real.log 4))
        (le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1)))
      linarith [hLle i, h1]
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog4
  have hthin : ∀ i, UC.constant < Real.exp ((V.path (i + q₀)).anchor - 𝔅 / 2) := by
    intro i
    have hC0 := UC.constant_positive
    have hlogC : Real.log (UC.constant + 1) ≤ (V.path (i + q₀)).anchor - 𝔅 / 2 := by
      linarith [hLle i, le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))]
    calc UC.constant < UC.constant + 1 := by linarith
      _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 hlogC
  have hmem (i : ℕ) :=
    exists_seedTest_geometry X R T P hP Sup hSup V hVw hVp hVf hVd U UC hUC
      (i + q₀) (hfirst i) (herr i) (hexp i) (hthin i)
  choose t ht using hmem
  have hpath (i : ℕ) := (ht i).1
  have hord (i : ℕ) := (ht i).2.1
  have hwork (i : ℕ) := (ht i).2.2.1
  have hgeom (i : ℕ) := (ht i).2.2.2.1
  have hbr (i : ℕ) := (ht i).2.2.2.2.1
  have hbgv (i : ℕ) := (ht i).2.2.2.2.2.1
  have hfree (i : ℕ) := (ht i).2.2.2.2.2.2.2.2.1
  have hhalf (i : ℕ) := (ht i).2.2.2.2.2.2.2.2.2.1
  -- uniform jets of the ordinary tests
  have hjet : ∀ i j r, r ≤ (𝒲).jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (t i).ordinary.domain →
      ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
      (0 < r → ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤
        μ.value u) := by
    intro i j r hr u hu
    obtain ⟨-, -, hOd, hOr⟩ := hord i
    rw [hOd] at hu
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re] at hu
    rw [hOr]
    have hbd := hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j
    have ha := V.same_anchor (i + q₀)
    exact hjets (b j) (T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j) - b j)
      ((seedPaths T).path (i + q₀)).anchor
      (seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
      (div_pos (seedRate_spec 𝒲).1 (by positivity)) le_rfl hbd.2 hbd.1 r u hr
      (by rw [← ha]; linarith [hu.1])
  -- controlled chart backgrounds of the Taylor order
  have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
  have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
  have hbgdom : ∀ i sign j l, ((t i).geometry.room sign j).domain ⊆
      (VT.background (i + q₀) sign j l).domain := by
    intro i sign j l z hz
    have h2 := VT.background_domain (i + q₀)
      ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
      sign j l
    rw [hVTV, hVTw'] at h2
    exact h2 ((hbr i) sign j hz)
  have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
      (fun z => ((t i).geometry.determination sign j).background z l)
      ((t i).geometry.room sign j).domain := by
    intro i sign j l z hz
    have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
        ((VT.path (i + q₀)).anchor - 𝔅) := by
      rw [hVTV, hVTw']
      exact (hbr i) sign j hz
    have h3 : (VT.background (i + q₀) sign j l).value z =
        (VT.determination (i + q₀) sign j).background z l :=
      VT.current_background _
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l hr
    show (VT.background (i + q₀) sign j l).value z =
      ((t i).geometry.determination sign j).background z l
    rw [h3, (hbgv i) sign j z hz l, hVTd]
    rfl
  have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
      ((t i).path.referenceBackground u l : ℂ) := by
    intro i sign j l u
    rw [VT.real_background, hVTV, (hpath i).2.2.2.2]
  -- individual return of the ordinary tests
  have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
      (t i).ordinary.real_reference u ∈ W' := by
    intro W' hW' hb i
    obtain ⟨-, -, -, hOr⟩ := hord i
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
      startFloor := (𝒲).backstep
      start_floor := fun i sign j _ => by
        rw [(t i).geometry.common_start sign j, (hgeom i).1, (hpath i).2.1]
      polylogBound := UC.polylogPower
      polylog_bound := fun i => (hgeom i).2.2.2.1
      bufferBound := max UC.bufferPower 6
      buffer_bound := fun i => (hgeom i).2.2.2.2.1
      free_rules := hfree
      cap_control := FamilyCapControl.of_variation T.flag_saturated V t (fun i => i + q₀)
        (fun i => (ht i).1.2.2.1) (fun i => (ht i).1.2.1) (by
          change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
          linarith only [(X.plan R).working.backstep_nonnegative])
      ordinary_forward_strip := fun i z hz _ hw => by
        have hstart := (hgeom i).1
        have hdom := (hord i).2.2.1
        rw [hstart] at hz
        rw [hhalf i] at hw
        rw [hdom]
        exact ⟨by linarith, hw⟩
      ordinary_room_width := fun i sign j z hz => by
        have hdom := (hord i).2.2.1
        have hz' := ((t i).room_ordinary_range hz).1
        rw [hdom] at hz'
        rw [hhalf i]
        exact hz'.2
      anchorFloor := -L
      anchor_floor := fun i => by
        rw [neg_neg, (hpath i).2.1]
        exact hlate i
      commonBound := max (max Mj UC.constant) VT.constant
      commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
      smallJets := fun _ => μ
      threshold := T₀
      logarithm_comparisons := hT₀l
      speed_comparisons := hT₀s
      gap_comparisons := hT₀g
      speed_gap_comparisons := hT₀sg
      comparisons_diverge := fun i e he => by
        rw [rateExpression_eval_eq_of_referenceLog (hpath i).2.2.2.1 (hpath i).2.1]
        exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
          (hT₀k e he)
      ordinary_jet_bound := fun i j r hr u hu _ =>
        ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
      backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
      background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
      background_value := hbgval
      background_reference := hbgref
      background_bound := fun i sign j l =>
        (VT.background_bound _ _ _ _).trans (le_max_right _ _)
      geometry_bound := fun i =>
        (hgeom i).2.1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      geometry_error := UC.error
      geometry_error_bound := fun i u _ => (hgeom i).2.2.1 u
      individual_return := hret
      ordinary_room_growth := OrdinaryRoomGrowth.of_expInterpolant t T₀ (max UC.bufferPower 6)
        (fun i => (hgeom i).2.2.2.2.1)
        (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
        (fun i => seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
        (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate 𝒲) Kb
        (fun i => div_nonneg (seedRate_spec 𝒲).1.le (by positivity))
        (fun i => div_le_self (seedRate_spec 𝒲).1.le
          (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
        (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
        (fun i => (hord i).2.2.1.subset.trans fun _ hz => hz.2) (fun i => (hord i).1)
      ordinary_room_drift := OrdinaryRoomDrift.of_expInterpolant t
        (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
        (fun i => seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
        (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate 𝒲) Kb
        (fun i => div_nonneg (seedRate_spec 𝒲).1.le (by positivity))
        (fun i => div_le_self (seedRate_spec 𝒲).1.le
          (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
        (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
        (fun i => (hord i).2.2.1.subset.trans fun _ hz => hz.2) (fun i => (hord i).1)
        (fun i => (hord i).2.2.2)
      ordinary_derivative_taylor :=
        Hilbert16.TerminalAtlas.InitialChartData.gaussianOrdinaryDerivativeTaylor t
          (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
          (fun i => seedRate 𝒲 / (1 + |((seedPaths T).path (i + q₀)).anchor|))
          (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate 𝒲) Kb
          (fun i => div_nonneg (seedRate_spec 𝒲).1.le (by positivity))
          (fun i => div_le_self (seedRate_spec 𝒲).1.le
            (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
          (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
          (fun i => (hord i).2.2.1.subset.trans fun _ hz => hz.2) (fun i => (hord i).1)
          (fun i => (hord i).2.2.2) _ }
  have hfar : ∀ e ∈ Tf.threshold.comparisons,
      Tendsto (fun i => e.1.eval (Tf.test i).path (Tf.test i).workingAnchor) atTop atTop := by
    intro e he
    refine tendsto_atTop.2 fun c => ?_
    obtain ⟨q₃, hq₃⟩ := standardKind_tail_large V T.flag_saturated hJ (hT₀k e he) c
    refine eventually_atTop.2 ⟨q₃, fun i hi => ?_⟩
    change c ≤ e.1.eval (t i).path (t i).workingAnchor
    rw [rateExpression_eval_eq_of_referenceLog (hpath i).2.2.2.1 (hpath i).2.1, hwork i]
    exact hq₃ (i + q₀) (by omega) _ (by
      change (V.path (i + q₀)).anchor - 𝔅 < _
      linarith)
  have hforward : Tf.UniformForwardThresholds := by
    intro H hH bk hbk
    have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
      intro e he
      obtain ⟨t', ht', heq⟩ := hH e he
      rw [heq]
      exact hT₀k t' ht'
    obtain ⟨q₃, hq₃⟩ := seed_tail_ready V T.flag_saturated hJ H hHk
    refine ⟨q₃, fun i hi u hu e he => ?_⟩
    change (t i).workingAnchor - bk ≤ u at hu
    change e.2 ≤ e.1.eval (t i).path u
    rw [rateExpression_eval_eq_of_referenceLog (hpath i).2.2.2.1 (hpath i).2.1]
    rw [hwork i] at hu
    exact hq₃ (i + q₀) (by omega) u (by
      change (V.path (i + q₀)).anchor - 𝔅 < u
      have htwice : 𝔅 = 2 * ((𝒲).backstep + 3) := by unfold seedBackstep; ring
      have hbig : bk < 𝔅 := by linarith [htwice, hbk, hbs]
      linarith [hbig, hu]) e he
  refine ⟨q₀, Tf, le_max_left _ _, hanchor, fun e he => hT₀k e he, hfar, hforward, ?_⟩
  intro i
  exact ht i

end Hilbert16.RawPackets.FramePathSupply
