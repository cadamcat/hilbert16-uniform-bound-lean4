import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsAnchorStarts
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.VariationCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomDrift
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantRoomGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.KindDiverges
import Hilbert16.OneRateLayers.PathSupply.Pending.OrdinaryRoomBound
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedJets
import Hilbert16.OneRateLayers.PathSupply.Pending.StandardThreshold
import Hilbert16.OneRateLayers.PathSupply.SeedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
/-! # Controlled seed families before evaluating the constant atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- The chart variations give one controlled family through a tail of the
targets, retaining the selected free functions and their actual geometry. -/
theorem exists_seedControlledFamily (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R)
    (P : ℕ → FreePath F) (hP : SeedChartPaths R T P)
    (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T)) (hSup : Sup.path = P) :
    ∃ J : ℕ, 2 ≤ J ∧ ∃ W : ControlledPathVariations (seedPaths T) J,
    ∃ U : UniformPathEstimates W (R.jetOrder + R.taylorOrder),
    ∃ UC : UniformContourConstruction U R.minimumSideWeight 2 (seedCeiling R),
    ∃ qbase : ℕ, UC.first ≤ qbase ∧ ∃ Tf : ControlledPacketTests F b R ℕ,
      (∀ i, SeedTestSpec R T UC (i + qbase) (Tf.test i)) ∧
      (∀ e ∈ Tf.threshold.comparisons, StandardKind e.1) := by
  classical
  have hB0 : 0 < (seedBackstep R) := seedBackstep_pos R
  have hB2 : (seedBackstep R) / 2 = (R).backstep + 3 := by unfold seedBackstep; ring
  have hbs := (R).backstep_nonnegative
  set N := (R).jetOrder + (R).taylorOrder with hN
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof T.flag_saturated hB0.le
    (seedPaths T) N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := exists_uniformContours_seed U hB0 (R).minimumSideWeight 2
    (R).minimumSideWeight_positive ⟨le_rfl, by norm_num⟩ (seedCeiling R) (seedCeiling_pos R)
    T.flag_saturated (by omega)
  obtain ⟨T₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  let Th : RateThreshold m := T₀
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hT₀k
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) + (seedBackstep R) / 2 + 1 with hL
  set Lprofile := max L (2 * seedRate R) with hLprofile
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop Lprofile)
  obtain ⟨Kb, -, hKb⟩ := ordinaryRoom_bounded (R).ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := seedJet_bounds (seedRate R) ((seedBackstep R) / 2 + 1) Kb (seedRate_spec R).1
    (by linarith) (R).jetOrder
  set qbase := max UC.first q₂
  obtain ⟨Tf0, hthreshold0, hspec0⟩ :
      ∃ Tf0 : ControlledPacketTests F b R ℕ,
        Tf0.threshold = Th ∧
        ∀ i, SeedTestSpec R T UC (i + qbase) (Tf0.test i) := by
    let q₀ := qbase
    have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by omega
    have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
      intro i
      have hi := (le_max_left L (2 * seedRate R)).trans (hq₂ (i + q₀) (by omega))
      simpa [Hilbert16.FlagPaths.anchorOf] using hi
    have hmem : ∀ i, ∃ t : PacketTest F n b R,
        SeedTestSpec R T UC (i + q₀) t := by
      intro i
      have hL' := hlate i
      have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx3 := le_max_left Serr (Real.log 4)
      have hmx4 := le_max_right Serr (Real.log 4)
      have hC0 := UC.constant_positive
      refine exists_seedTest R T P hP Sup hSup V hVw hVp hVf hVd U UC hUC (i + q₀)
        (hfirst i) ?_ ?_ ?_
      · intro u hu
        exact hSerr u (by linarith)
      · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · calc UC.constant < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    choose t hs using hmem
    have ht := fun i => (hs i).1
    -- uniform jets of the ordinary tests
    have hjet : ∀ i j r, r ≤ (R).jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (t i).ordinary.domain →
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
        (seedRate R / (1 + |((seedPaths T).path (i + q₀)).anchor|))
        (div_pos (seedRate_spec R).1 (by positivity)) le_rfl hbd.2 hbd.1 r u hr
        (by rw [← ha]; linarith [hu.1])
    -- controlled chart backgrounds of the Taylor order
    obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (R).taylorOrder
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
          ((VT.path (i + q₀)).anchor - (seedBackstep R)) := by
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
      set δ := seedRate R / (1 + |((seedPaths T).path (i + q₀)).anchor|) with hδ
      set a₀ := ((seedPaths T).path (i + q₀)).anchor with ha₀
      have hδ0 : 0 < δ := div_pos (seedRate_spec R).1 (by positivity)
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
    let Tf : ControlledPacketTests F b R ℕ :=
      { test := t
        startFloor := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((R).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).startFloor
        start_floor := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((R).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).start_floor
        polylogBound := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((R).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).polylogBound
        polylog_bound := (Classical.choice (angularControls_anchorStarts t (fun i => (V.path (i + q₀)).anchor)
          ((R).backstep) (fun i => (ht i).1.2.1) (fun i => (ht i).2.2.2.1.1)
          UC.polylogPower (fun i => (ht i).2.2.2.1.2.2.2.1)
          (max UC.bufferPower 6) (fun i => (ht i).2.2.2.1.2.2.2.2.1))).polylog_bound
        bufferBound := max UC.bufferPower 6
        buffer_bound := fun i => (ht i).2.2.2.1.2.2.2.2.1
        free_rules := fun i => (ht i).2.2.2.2.2.2.2.2.1
        cap_control := FamilyCapControl.of_variation T.flag_saturated V t (fun i => i + q₀)
          (fun i => (ht i).1.2.2.1) (fun i => (ht i).1.2.1) (by
            change R.backstep ≤ 2 * (R.backstep + 3)
            linarith only [R.backstep_nonnegative])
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
          (fun i => seedRate R / (1 + |((seedPaths T).path (i + q₀)).anchor|))
          (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate R) Kb
          (fun i => div_nonneg (seedRate_spec R).1.le (by positivity))
          (fun i => div_le_self (seedRate_spec R).1.le
            (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
          (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
          (fun i => (ht i).2.1.2.2.1.subset.trans fun _ hz => hz.2) (fun i => (ht i).2.1.1)
        ordinary_room_drift := OrdinaryRoomDrift.of_expInterpolant t
          (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
          (fun i => seedRate R / (1 + |((seedPaths T).path (i + q₀)).anchor|))
          (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate R) Kb
          (fun i => div_nonneg (seedRate_spec R).1.le (by positivity))
          (fun i => div_le_self (seedRate_spec R).1.le
            (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
          (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
          (fun i => (ht i).2.1.2.2.1.subset.trans fun _ hz => hz.2) (fun i => (ht i).2.1.1)
          (fun i => (ht i).2.1.2.2.2)
        ordinary_derivative_taylor :=
          Hilbert16.TerminalAtlas.InitialChartData.gaussianOrdinaryDerivativeTaylor t
            (fun i j => T.point ((seedPaths T).subsequence (i + q₀)) (Fin.castAdd k j))
            (fun i => seedRate R / (1 + |((seedPaths T).path (i + q₀)).anchor|))
            (fun i => ((seedPaths T).path (i + q₀)).anchor) (seedRate R) Kb
            (fun i => div_nonneg (seedRate_spec R).1.le (by positivity))
            (fun i => div_le_self (seedRate_spec R).1.le
              (by have := abs_nonneg ((seedPaths T).path (i + q₀)).anchor; linarith))
            (fun i j => (hKb _ (T.ordinary_range ((seedPaths T).subsequence (i + q₀))) j).1)
            (fun i => (ht i).2.1.2.2.1.subset.trans fun _ hz => hz.2) (fun i => (ht i).2.1.1)
            (fun i => (ht i).2.1.2.2.2) _ }
    exact ⟨Tf, rfl, hs⟩
  refine ⟨J, by omega, V, U, UC, qbase, le_max_left _ _, Tf0, hspec0, ?_⟩
  intro e he
  rw [hthreshold0] at he
  exact hT₀k e he

end Hilbert16.TerminalAtlas.InitialChartData
