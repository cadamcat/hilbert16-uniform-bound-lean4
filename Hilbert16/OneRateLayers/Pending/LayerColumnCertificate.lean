import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsOfCutoff
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.BoxNear
import Hilbert16.OneRateLayers.Pending.CentralAnalyticOuter
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.AbsentDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.BackgroundOverlay
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.CentralDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ColumnControls
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialPolarJetBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.LatePrefixLogBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.LeadRowFirst
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NonnegativeRow
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationLogBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.PrefixDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.RawBoundsTransport
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.TerminalOverlay
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.WeightedPrefixLogBound
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerPointMotion
import Hilbert16.OneRateLayers.Pending.NumericalScaleDominationRooms
import Hilbert16.OneRateLayers.Pending.PassageJetBound
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
/-! # Column certificates of a layer jet on the frame overlays -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The central passage is analytic and uniformly bounded on balls whose radii are
inverse powers of a bound for the retained scales. The ordinary box and the passage's
sector margin provide the fixed slack in the bounded arguments and the clock.
Source: `07-regular.tex:62–136,528–557`; `04-calculus.tex:90–158`. -/
private theorem layer_columnCentral_ball (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ C₀ M : ℝ, 1 ≤ C₀ ∧ 0 ≤ M ∧ ∀ (j : Fin m) (W : ℝ), 1 ≤ W →
      ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) →
        ((layerBaseChartData A).point x₀).1 ∈ clockSector Φ.sectorThreshold Φ.sectorSlope →
        j ≤ layerLeadNode A →
        (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
        AnalyticOnNhd ℂ
          (fun x => layerComplexJet Φ C word ((layerBaseChartData A).point x))
          (Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)),
          ‖layerComplexJet Φ C word ((layerBaseChartData A).point x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := Φ.exists_jet_bound C word
  let δ : ℝ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2
  have hδ : 0 < δ := div_pos
    (lt_min B.amplitude_positive (lt_min B.input_positive B.parameter_positive)) two_pos
  obtain ⟨C₀, hC₀, hmotion⟩ := layerPoint_motion A hδ
  refine ⟨C₀, max 1 M, hC₀, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro j W hW x₀ hbox hclock hj hscale
  have hord : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (layerChartRadius A) :=
    (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) (layerChartRadius_pos A) hbox.1).2
  have hb₀ : ((layerBaseChartData A).point x₀).2 ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius := by
    change layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈ _
    have hmargin : 0 ≤ layerBoxMargin B A := le_max_left _ _
    exact layerBoundedBox_mono (by linarith) (by linarith) (by linarith) hbox.2
  have hmove : ∀ x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
      ‖((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point x₀).1‖ < 1 / 2 ∧
      ‖((layerBaseChartData A).point x).2 - ((layerBaseChartData A).point x₀).2‖ < δ := by
    intro x hx
    exact hmotion j hj W hW x₀ x hord hscale
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  have hb : ∀ x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)),
      ((layerBaseChartData A).point x).2 ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius)
          (3 / 2 * B.parameterRadius) :=
    fun x hx => mem_layerBoundedBox_of_near hb₀ (hmove x hx).2.2.le
  constructor
  · intro x hx
    refine analyticAt_layerCentral_outer Φ (layerBaseChartData A) word (hmove x hx).1 ⟨?_, ?_⟩
    · apply Φ.sector_margin _ hclock
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((hmove x hx).2.1).trans_le (by norm_num)
    · exact layerBoundedBox_mono (by linarith [B.amplitude_positive])
        (by linarith [B.input_positive]) (by linarith [B.parameter_positive]) (hb x hx)
  · intro x hx
    exact (hM _ hclock _ (hmove x hx).2.1 (hb x hx)).trans (le_max_right _ _)

/-- Logarithmic bounds for the independent jets of the central passage depend linearly
on a logarithmic bound for its retained scales.
Source: `07-regular.tex:528–557`; `04-calculus.tex:90–158,245–313`. -/
private theorem layer_columnCentral_logJetBound (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Nw : ℕ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (j : Fin m) (s : ℝ), 0 ≤ s →
      ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) →
        ((layerBaseChartData A).point x₀).1 ∈ clockSector Φ.sectorThreshold Φ.sectorSlope →
        j ≤ layerLeadNode A →
        (∀ l, j ≤ l → logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (fun x => layerComplexJet Φ C word ((layerBaseChartData A).point x)) x₀) ≤
            Kc * s + Kc := by
  obtain ⟨C₀, M, hC₀, hM, hball⟩ := layer_columnCentral_ball (Φ := Φ) C A word
  have hCpos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let ε : ℝ := (C₀ ^ (m + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (pow_pos hCpos _)
  have hε₁ : ε ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  obtain ⟨Kc, hKc, hjet⟩ := exists_expBall_logJetBound (d := n + k) Nw ε M (m + 1 : ℕ)
    hε hε₁ hM (by positivity)
  refine ⟨Kc, hKc, ?_⟩
  intro j s hs x₀ hbox hclock hj hscale wd hwd
  have hW : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hnorm : ∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hl
    calc
      _ ≤ max 1 ‖flagScales (layerChartExtension A) x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales (layerChartExtension A) x₀ l)) := by
        rw [logPlusNorm, Real.exp_log (by positivity)]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr (hscale l hl)
  obtain ⟨ha, hb⟩ := hball j (Real.exp s) hW x₀ hbox hclock hj hnorm
  have hrad : 1 / (C₀ * Real.exp s) ^ (m + 1) =
      ε * Real.exp (-((m + 1 : ℕ) * s)) := by
    rw [Real.exp_neg, Real.exp_nat_mul]
    simp only [ε, mul_pow, one_div, mul_inv]
  apply hjet s hs _ x₀ (by simpa only [← hrad] using ha) ?_ wd hwd
  intro x hx
  have hbase : ‖layerComplexJet Φ C word ((layerBaseChartData A).point x)‖ ≤ M :=
    hb x (by simpa only [← hrad] using hx)
  exact hbase.trans (le_mul_of_one_le_right hM (Real.one_le_exp (by positivity)))

/-- The leading scale stays uniformly away from zero, and its logarithm and the
late presentation arguments are controlled by the retained scales in any earlier room.
Use full-room ratio dominance for the positive leading dependency, and the finite
exponential formulas for the leading logarithm and the late arguments.
Source: `07-regular.tex:449–526,568–600`; `02-flags.tex:581–727`. -/
private theorem layer_columnWeighted_scaleControls (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (j : Fin m) (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A) :
    ∃ η : ℝ, 0 < η ∧ ∃ Cw : ℝ, 1 ≤ Cw ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (rj : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → rj ≤ j →
        z ∈ ((T.test i).geometry.room sign rj).domain → H.Ready (T.test i).path z.re →
        (∀ l, rj ≤ l → |(((T.test i).geometry.determination sign rj).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign rj).scale l z) ≤ s) →
        η ≤ ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ ∧
        logPlusNorm (flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)) ≤
          Cw * s + Cw ∧
        ∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
          logPlusNorm (((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val
            ((T.test i).input z)).1 t) ≤ Cw * s + Cw := by
  classical
  let W := (layerRequestPlan X C hC A word Rq).working
  let P := layerPresentation X C word (layerChartData A) 0 0
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  have hlarge : O.ordinary.larger ⊆ W.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbox : ∀ (Tt : PacketTest F n b O) sign rj z,
      z ∈ (Tt.geometry.room sign rj).domain →
        Tt.ordinary.value z ∈ layerBoxRoom B (layerChartData A) := by
    intro Tt sign rj z hz
    exact (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _)
      (hlarge (Tt.room_ordinary_range hz).2)).1
  have hball : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain :=
    fun w hw => ball_layerChartRadius A (Metric.ball_subset_ball (by linarith) hw)
  obtain ⟨Kf, hKf⟩ := exists_layerFactor_restrict_bound (layerBaseChartData A) hρ hball
  have hfactor : ∀ (Tt : PacketTest F n b O) sign rj z,
      z ∈ (Tt.geometry.room sign rj).domain → ∀ t, ‖P.factor t (Tt.ordinary.value z)‖ ≤ Kf :=
    fun Tt sign rj z hz t => hKf _ (hbox Tt sign rj z hz).1 t
  have hW : ∀ t (h : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), h⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), h⟩| ≤
        O.minimumSideWeight := by
    intro t ht
    calc
      _ ≤ layerPresentationSideWeight A := le_layerPresentationSideWeight A t ht
      _ ≤ layerPlanSideWeight A + layerPresentationSideWeight A :=
        le_add_of_nonneg_left (layerPlanSideWeight_nonneg A)
      _ ≤ W.minimumSideWeight := layerRequestPlan_sideWeight X C hC A word Rq
      _ ≤ O.minimumSideWeight := hO.2.2.2.2.1
  let p := max T.bufferBound T.polylogBound
  obtain ⟨Ha, hHa, hsmall⟩ := presentation_argument_small P O Kf hfactor hW
    T.commonBound p T.geometry_error (δ := 1) zero_lt_one
  obtain ⟨KB₀, hKB₀⟩ := exists_background_ball_bound (layerBaseExtension D) hρ
    (fun w hw => (hball hw).1.1)
  let KB : ℝ := max KB₀ 0
  have hKB : 0 ≤ KB := le_max_right _ _
  have hbackground : ∀ i sign rj z, z ∈ ((T.test i).geometry.room sign rj).domain → ∀ l,
      ‖((T.test i).geometry.determination sign rj).background z l‖ ≤ KB := by
    intro i sign rj z hz l
    rw [(hrooms i).1 sign rj z hz l]
    have hw := (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) hρ (hbox (T.test i) sign rj z hz).1).2
    exact (hKB₀ _ hw l).trans (le_max_left _ _)
  obtain ⟨σ, hσfirst, hσpos, hσzero⟩ := layer_columnLeadRow_first A
  have hσval : σ.val = layerInverseIndex A := hσfirst.symm
  have hjσ : j ≤ σ := Fin.le_def.mpr (by omega)
  let Srow : ℝ := ∑ l, |F.coefficient (layerLeadNode A) l|
  have hSrow : 0 ≤ Srow := Finset.sum_nonneg fun l _ => abs_nonneg _
  let Kd : ℝ := Srow / F.coefficient (layerLeadNode A) σ + 1
  have hKd : 0 < Kd := by
    have h := div_nonneg hSrow hσpos.le
    dsimp only [Kd]
    linarith
  obtain ⟨Hη, hHη, hratio⟩ := chart_ratio_dominance (n := n) (b := b) (C := D)
    σ Kd hKd.le T.geometry_error
  let H : RateThreshold m := ⟨Hη.comparisons ++ Ha.comparisons⟩
  let Cw : ℝ := Srow + KB + 1
  have hCw : 1 ≤ Cw := by dsimp only [Cw]; linarith
  refine ⟨Real.exp (-KB), Real.exp_pos _, Cw, hCw, H, ?_, ?_⟩
  · intro e he
    have hchart : ChartComparison e := by
      rcases List.mem_append.mp he with he | he
      · exact hHη e he
      · exact hHa e he
    rcases hchart with ⟨l, hl⟩ | ⟨a, b', hab, hg⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons l
      exact ⟨t, ht, hl.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b' hab
      exact ⟨t, ht, hg.trans hte.symm⟩
  intro i sign rj z s hs hrj hz hready hscale
  have hrσ : rj ≤ σ := hrj.trans hjσ
  have hbg := (hrooms i).1 sign rj z hz
  have hinput := flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz hbg
  have hreadyη : Hη.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_left _ he)
  have hreadya : Ha.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ he)
  have hKdside : Kd ≤ (T.test i).geometry.sideWeight := by
    have h := (T.test i).geometry.dependency_dominance (layerLeadNode A) σ hσpos
      (fun l hl => hσzero l (Fin.lt_def.mp hl))
    dsimp only [Kd, Srow]
    linarith
  have hrat : ∀ l, σ < l →
      Kd * (((T.test i).geometry.determination sign rj).scale l z).re ≤
        (((T.test i).geometry.determination sign rj).scale σ z).re := by
    intro l hσl
    have h := hratio (layerChartExtension A) (T.test i) (hrooms i) hKdside
      (fun u hu => T.geometry_error_bound i u ((T.test i).cut_lt_of_commonStart_lt hu).le)
      sign rj z hrσ hz hreadyη l hσl
    rwa [hinput l, hinput σ] at h
  have hpos : ∀ l, rj ≤ l → 0 ≤ (((T.test i).geometry.determination sign rj).scale l z).re := by
    intro l hrl
    have hret := (T.test i).geometry.retained_buffer sign rj l z hrl hz
    have href := (T.test i).geometry.reference_positive sign rj l z.re hz.1
    exact (lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)) hret).le
  have hsumK : ∑ l ∈ Finset.univ.filter (σ < ·), |F.coefficient (layerLeadNode A) l| ≤
      F.coefficient (layerLeadNode A) σ * Kd := by
    have hsum : ∑ l ∈ Finset.univ.filter (σ < ·), |F.coefficient (layerLeadNode A) l| ≤ Srow :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun l _ _ => abs_nonneg _)
    have heq : F.coefficient (layerLeadNode A) σ * Kd = Srow + F.coefficient (layerLeadNode A) σ := by
      dsimp only [Kd]
      field_simp [hσpos.ne']
    rw [heq]
    linarith
  have hsum0 := column_row_sum_nonnegative (F.coefficient (layerLeadNode A)) σ
    (fun l => (((T.test i).geometry.determination sign rj).scale l z).re) Kd hσpos hσzero
    (hpos σ hrσ) (fun l hσl => hpos l (hrσ.trans hσl.le)) hKd hrat hsumK
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))
  have hlead : ((T.test i).geometry.determination sign rj).scale (layerLeadNode A) z =
      Complex.exp (∑ l, (F.coefficient (layerLeadNode A) l : ℂ) *
        ((T.test i).geometry.determination sign rj).scale l z +
        ((T.test i).geometry.determination sign rj).background z (layerLeadNode A)) := by
    simp only [BandDetermination.scale]
    rw [((T.test i).geometry.determination sign rj).dependency_identity z
      ((T.test i).geometry.domain_inside sign rj hz) (layerLeadNode A) hdep]
  have hre : (∑ l, (F.coefficient (layerLeadNode A) l : ℂ) *
      ((T.test i).geometry.determination sign rj).scale l z).re =
      ∑ l, F.coefficient (layerLeadNode A) l *
        (((T.test i).geometry.determination sign rj).scale l z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
  have hBn := hbackground i sign rj z hz (layerLeadNode A)
  have hBlower : -KB ≤ (((T.test i).geometry.determination sign rj).background z (layerLeadNode A)).re := by
    linarith [(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hBn)]
  have hBupper : (((T.test i).geometry.determination sign rj).background z (layerLeadNode A)).re ≤ KB :=
    (Complex.re_le_norm _).trans hBn
  refine ⟨?_, ?_, ?_⟩
  · rw [hinput (layerLeadNode A), hlead, Complex.norm_exp, Real.exp_le_exp, Complex.add_re, hre]
    linarith
  · have hsum : (∑ l, (F.coefficient (layerLeadNode A) l : ℂ) *
        ((T.test i).geometry.determination sign rj).scale l z).re ≤ Srow * s := by
      rw [hre]
      calc
        _ ≤ ∑ l, |F.coefficient (layerLeadNode A) l| * s := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hlσ : l.val < σ.val
          · rw [hσzero l hlσ]; simp
          · have hrl : rj ≤ l := Fin.le_def.mpr (by have := Fin.le_def.mp hrσ; omega)
            have hh := hscale l hrl
            have hlog : 0 ≤ logPlusNorm (((T.test i).geometry.determination sign rj).scale l z) :=
              Real.log_nonneg (le_max_left _ _)
            calc
              _ ≤ |F.coefficient (layerLeadNode A) l *
                  (((T.test i).geometry.determination sign rj).scale l z).re| := le_abs_self _
              _ = |F.coefficient (layerLeadNode A) l| *
                  |(((T.test i).geometry.determination sign rj).scale l z).re| := abs_mul _ _
              _ ≤ |F.coefficient (layerLeadNode A) l| * s :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = Srow * s := by rw [← Finset.sum_mul]
    have hn : ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ ≤
        Real.exp (Srow * s + KB) := by
      rw [hinput (layerLeadNode A), hlead, Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
      linarith
    have hupper : logPlusNorm (flagScales (layerChartExtension A) ((T.test i).input z)
        (layerLeadNode A)) ≤ Srow * s + KB := by
      have hexp : 1 ≤ Real.exp (Srow * s + KB) := Real.one_le_exp (by positivity)
      have hlog := Real.log_le_log (by positivity) (max_le hexp hn)
      rwa [Real.log_exp] at hlog
    exact hupper.trans (by dsimp only [Cw]; nlinarith)
  · intro t ht
    have hta : ¬ P.Early rj.val t := fun h => ht (lt_of_lt_of_le h (Fin.le_def.mp hrj))
    have hn := hsmall (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _))
      ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i) sign rj z hz hreadya t hta
    rw [PacketTest.errorFromStart_input] at hn
    have heq : (P.pointAt j.val ((T.test i).input z)).1 t = P.argument t ((T.test i).input z) := by
      change (if P.Early j.val t then 0 else P.argument t ((T.test i).input z)) = _
      exact if_neg ht
    change logPlusNorm ((P.pointAt j.val ((T.test i).input z)).1 t) ≤ _
    rw [heq]
    have hzlog : logPlusNorm (P.argument t ((T.test i).input z)) = 0 := by
      simp only [logPlusNorm, max_eq_left hn, Real.log_one]
    rw [hzlog]
    have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
    positivity

/-- A nonterminal raw is controlled at its domain points by the scales of any room
retaining its label's band. Central, absent, late and weighted prefixes use their
independent-variable estimates with the same actual input.
Source: `07-regular.tex:449–557,568–600`; `04-calculus.tex:90–158,245–313`. -/
private theorem layer_columnNonterminal_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i roomSign (rj : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → rj ≤ j →
        z ∈ ((T.test i).geometry.room roomSign rj).domain → H.Ready (T.test i).path z.re →
        z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
        (∀ l, rj ≤ l → |(((T.test i).geometry.determination roomSign rj).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination roomSign rj).scale l z) ≤ s) →
        ∀ wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives,
          logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet wd z) ≤ Kr * s + Kr := by
  let Nw := (layerRequestPlan X C hC A word Rq).working.derivatives.sup List.length
  have hinput : ∀ i roomSign rj z, z ∈ ((T.test i).geometry.room roomSign rj).domain →
      ∀ l, flagScales (layerChartExtension A) ((T.test i).input z) l =
        ((T.test i).geometry.determination roomSign rj).scale l z := by
    intro i roomSign rj z hz
    exact flagScales_input_eq_scale (layerChartExtension A) _ hz
      (chartBackground_of_evaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
        (Ev i) roomSign rj z ((T.test i).mem_weaken_domain_of_backstep
          (PacketRequest.frameOverlay_refines_right hO) rfl hz))
  rcases layerLabel_cover X C A word sign j α with hc | hp | ha
  · obtain ⟨Kc, hKc, hcentral⟩ := layer_columnCentral_logJetBound (Φ := Φ) C A word Nw
    refine ⟨Kc, hKc, ⟨[]⟩, by simp, ?_⟩
    intro i roomSign rj z s hs hrj hz _ hd hscale wd hwd
    obtain ⟨hx, hjet⟩ := layerCentral_jet_eq_of_mem_domain X C hC A word (Ev i) hc hd
    have hjlead : j ≤ layerLeadNode A := by
      rcases hc with h0 | ⟨_, hle⟩
      · exact Fin.le_def.mpr (by omega)
      · exact Fin.le_def.mpr hle
    have hlarge : O.ordinary.larger ⊆ (layerRequestPlan X C hC A word Rq).working.ordinary.larger :=
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbox : complexOrdinaryPart ((T.test i).input z) ∈ layerBoxRoom B (layerChartData A) := by
      have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
        funext l
        simp [complexOrdinaryPart, PacketTest.input]
      rw [hord]
      exact (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
        (germ_mem_layerPlanRoom X C hC A word _)
        (hlarge ((T.test i).room_ordinary_range hz).2)).1
    rw [hjet wd, layerChartData_point]
    apply hcentral j s hs ((T.test i).input z) hbox (by
      have hclock := hx.2.1
      rw [layerChartData_point] at hclock
      exact hclock) hjlead (fun l hjl => ?_) wd (Finset.le_sup hwd)
    rw [hinput i roomSign rj z hz l]
    have h := hscale l (hrj.trans hjl)
    linarith [abs_nonneg (((T.test i).geometry.determination roomSign rj).scale l z).re]
  · by_cases hσ : layerInverseIndex A < j.val
    · obtain ⟨Kl, hKl, hlate⟩ := layerPrefixLate_logJetBound X C word A Nw j α hp.2.2 hσ
      refine ⟨Kl, hKl, ⟨[]⟩, by simp, ?_⟩
      intro i roomSign rj z s hs hrj hz _ hd hscale wd hwd
      obtain ⟨hx, hjet⟩ := layerPrefix_jet_eq_of_mem_domain X C hC A word (Ev i) hp hd
      rw [hjet wd]
      apply hlate s hs ((T.test i).input z) hx (fun l hjl => ?_) wd (Finset.le_sup hwd)
      rw [hinput i roomSign rj z hz l]
      exact hscale l (hrj.trans hjl)
    · have hσ' : j.val ≤ layerInverseIndex A := by omega
      obtain ⟨η, hη, Cw, hCw, H, hH, hcontrols⟩ :=
        layer_columnWeighted_scaleControls X C hC A word Rq O hO T hrooms j hp.2.2 hσ'
      obtain ⟨Kw, hKw, hweighted⟩ := layerPrefixWeighted_logJetBound X C word A Nw j α hp.2.2 hσ' hη
      have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
      refine ⟨Kw * Cw + Kw, by positivity, H, hH, ?_⟩
      intro i roomSign rj z s hs hrj hz hready hd hscale wd hwd
      obtain ⟨hx, hjet⟩ := layerPrefix_jet_eq_of_mem_domain X C hC A word (Ev i) hp hd
      obtain ⟨hlower, hlead, hargs⟩ := hcontrols i roomSign rj z s hs hrj hz hready hscale
      have hs' : 0 ≤ Cw * s + Cw := by positivity
      have hraise : s ≤ Cw * s + Cw := by nlinarith
      rw [hjet wd]
      have hbound := hweighted (Cw * s + Cw) hs' ((T.test i).input z) hx (fun l hjl => by
        rw [hinput i roomSign rj z hz l]
        exact (hscale l (hrj.trans hjl)).trans hraise) hlower hlead hargs wd (Finset.le_sup hwd)
      change logPlusNorm (complexIndependentJet wd
        (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) ((T.test i).input z)) ≤ _
      nlinarith
  · refine ⟨0, le_rfl, ⟨[]⟩, by simp, ?_⟩
    intro i roomSign rj z s hs hrj hz _ hd hscale wd hwd
    rw [layerAbsent_jet_eq_zero_of_mem_domain X C hC A word (Ev i) ha hd wd]
    simp [logPlusNorm]

/-- The finite requested set has one common logarithmic raw bound and one threshold.
The terminal estimate is uniform without a scale hypothesis; all other labels use the
room retaining their index. Source: `07-regular.tex:478–557,568–600`. -/
private theorem layer_columnRequested_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ sign α, (layerRequestPlan X C hC A word Rq).working.RequestedMainLabel sign α →
        ∀ i roomSign (rj : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → rj.val ≤ α.1.val →
        z ∈ ((T.test i).geometry.room roomSign rj).domain → H.Ready (T.test i).path z.re →
        z ∈ (Ev i).domain sign α →
        (∀ l, rj ≤ l → |(((T.test i).geometry.determination roomSign rj).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination roomSign rj).scale l z) ≤ s) →
        ∀ wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives,
          logPlusNorm (((Ev i).raw sign α).jet wd z) ≤ Kr * s + Kr := by
  classical
  let W := (layerRequestPlan X C hC A word Rq).working
  let L := {p : Bool × PacketLabel m // p ∈ requestedMainLabels W}
  obtain ⟨Kt, hKt, hterminal⟩ :=
    layer_terminal_logBound_on_overlay X C hC A word Rq O hO T Ev hdom
  have hlocal : ∀ p : L, ∃ Kr : ℝ, 0 ≤ Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i roomSign (rj : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → rj.val ≤ p.val.2.1.val →
        z ∈ ((T.test i).geometry.room roomSign rj).domain → H.Ready (T.test i).path z.re →
        z ∈ (Ev i).domain p.val.1 p.val.2 →
        (∀ l, rj ≤ l → |(((T.test i).geometry.determination roomSign rj).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination roomSign rj).scale l z) ≤ s) →
        ∀ wd ∈ W.derivatives,
          logPlusNorm (((Ev i).raw p.val.1 p.val.2).jet wd z) ≤ Kr * s + Kr := by
    rintro ⟨⟨sign, jj, α⟩, hlab⟩
    revert α
    refine Fin.lastCases ?_ (fun j => ?_) jj
    · intro α hlab
      refine ⟨Kt, hKt, ⟨[]⟩, by simp, ?_⟩
      intro i roomSign rj z s hs hrj hz _ hd hscale wd hwd
      exact (hterminal i sign ⟨Fin.last m, α⟩ rfl (mem_requestedMainLabels.mp hlab) wd hwd z hd).trans
        (by nlinarith)
    · intro α hlab
      exact layer_columnNonterminal_logJetBound X C hC A word Rq O hO T hrooms Ev sign j α
  choose Kr hKr Hr hHr hbound using hlocal
  let Kall : ℝ := ∑ p : L, Kr p
  have hKall : 0 ≤ Kall := Finset.sum_nonneg fun p _ => hKr p
  have hKle : ∀ p : L, Kr p ≤ Kall := fun p =>
    Finset.single_le_sum (fun q _ => hKr q) (Finset.mem_univ p)
  let H : RateThreshold m := ⟨(Finset.univ : Finset L).toList.flatMap
    (fun p => (Hr p).comparisons)⟩
  refine ⟨Kall, hKall, H, ?_, ?_⟩
  · intro e he
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
    exact hHr p e hp
  intro sign α hlab i roomSign rj z s hs hrj hz hready hd hscale wd hwd
  let p : L := ⟨(sign, α), mem_requestedMainLabels.mpr hlab⟩
  have hreadyp : (Hr p).Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_flatMap.mpr ⟨p, by simp, he⟩)
  exact (hbound p i roomSign rj z s hs hrj hz hreadyp hd hscale wd hwd).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hKle p) hs) (hKle p))

/-- One constant controls all normalization jets requested on an overlay.
Source: `04-calculus.tex:95–109,245–313,315–354`. -/
private theorem layer_columnNormalization_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (bounds : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ i sign r hr (z : ℂ) (s : ℝ), 0 ≤ s →
      z ∈ ((T.test i).geometry.room sign r.band).domain →
      (∀ l, r.band ≤ l → |(((T.test i).geometry.determination sign r.band).scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination sign r.band).scale l z) ≤ s) →
      ∀ wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives,
        logPlusNorm ((bounds.normalization i sign r hr).jet wd z) ≤ Kn * s + Kn := by
  classical
  let W := (layerRequestPlan X C hC A word Rq).working
  let L := {r : NormalizationRequest m // r ∈ W.normalizations}
  let Nw := W.derivatives.sup List.length
  choose Kn hKn hbound using fun r : L => layerNormalization_logJetBound A r.val Nw
  let Kall : ℝ := ∑ r : L, Kn r
  have hKall : 0 ≤ Kall := Finset.sum_nonneg fun r _ => hKn r
  have hKle : ∀ r : L, Kn r ≤ Kall := fun r =>
    Finset.single_le_sum (fun q _ => hKn q) (Finset.mem_univ r)
  refine ⟨Kall, hKall, ?_⟩
  intro i sign r hr z s hs hz hscale wd hwd
  let rr : L := ⟨r, hr⟩
  have hlarge : O.ordinary.larger ⊆ W.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbox : (T.test i).ordinary.value z ∈ layerBoxRoom B (layerChartData A) :=
    (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _)
      (hlarge ((T.test i).room_ordinary_range hz).2)).1
  have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hball : complexOrdinaryPart ((T.test i).input z) ∈
      Metric.ball (complexify b) (layerChartRadius A) := by
    rw [hord]
    exact (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) (layerChartRadius_pos A) hbox.1).2
  have hinput := flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz
    ((hrooms i).1 sign r.band z hz)
  rw [chartNormalization_formula_jet_eq (layerJet X C hC A word) (layerMap_nodes_pos A)
    (Ev i) sign r (bounds.normalization i sign r hr) wd ((T.test i).mem_weaken_domain_of_backstep
      (PacketRequest.frameOverlay_refines_right hO) rfl hz)]
  exact (hbound rr s hs ((T.test i).input z) hball (fun l hl => by
    rw [hinput l]
    exact hscale l hl) wd (Finset.le_sup hwd)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hKle rr) hs) (hKle rr))

/-- Full-room raw estimates, bounded backgrounds and ambient normalization estimates
supply both scale-domination clauses. The room's own retained scale makes the supplied
size parameter nonnegative, including when the cost variable is negative.
Source: `03-separation.tex:174–204`; `04-calculus.tex:291–312,407–429`. -/
private theorem layer_columnScaleDomination (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed Ev : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (Ev i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (bounds : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev)
    (Kr : ℝ) (hKr : 0 ≤ Kr) (Hraw : RateThreshold m)
    (hready : ∀ i u, bounds.threshold.Ready (T.test i).path u → Hraw.Ready (T.test i).path u)
    (hraw : ∀ sign α, (layerRequestPlan X C hC A word Rq).working.RequestedMainLabel sign α →
      ∀ i roomSign (rj : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → rj.val ≤ α.1.val →
      z ∈ ((T.test i).geometry.room roomSign rj).domain → Hraw.Ready (T.test i).path z.re →
      z ∈ (Ev i).domain sign α →
      (∀ l, rj ≤ l → |(((T.test i).geometry.determination roomSign rj).scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination roomSign rj).scale l z) ≤ s) →
      ∀ wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives,
        logPlusNorm (((Ev i).raw sign α).jet wd z) ≤ Kr * s + Kr) :
    NumericalChartFrameScaleDomination (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds := by
  obtain ⟨Kb, hKb, hbg⟩ := layer_overlayBackground_logJetBound X C hC A word Rq O hO T seed Ev hE
  obtain ⟨Kn, hKn, hnorm⟩ :=
    layer_columnNormalization_logJetBound X C hC A word Rq O hO T hrooms Ev bounds
  exact numericalScaleDomination_of_retainedRoomBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds
    Kr Kb Kn hKr hKb hKn (by
      intro i sign α z hz
      obtain ⟨s, j, hj, hz⟩ := hdom i sign α z hz
      exact ⟨s, j, hj, (T.test i).mem_weaken_domain_of_backstep
        (PacketRequest.frameOverlay_refines_right hO) rfl hz⟩)
    (fun sign α hα i roomSign j z s hs hj hz hr hd hscale wd hwd =>
      hraw sign α hα i roomSign j z s hs hj ((T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz) (hready i z.re hr) hd hscale wd hwd)
    (fun i roomSign j z hz sign' j' α l _hlab wd hwd _hd =>
      (hbg i roomSign j z ((T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz)).2 sign' j' α l wd hwd)
    (fun i sign j z hz l wd hwd => (hbg i sign j z ((T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz)).1 l wd hwd)
    (fun i sign r hr z s hs hz hscale wd hwd =>
      hnorm i sign r hr z s hs ((T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz) hscale wd hwd)

/- For the frame overlay P = W.frameOverlay O, change the input plan's Taylor order,
safe interval and collar window to those of O. The resulting working request Q refines P
and has its labels, derivative words, transitions, normalizations and column controls.
Apply the eventual raw bounds on Q, retaining any additional full-room estimate thresholds,
and transport them back to P.

For cross control, first restrict raw domains to rooms retaining their label index.
Central, late and weighted prefix estimates then bound every raw jet by Kr*s+Kr when
s bounds the retained scales of such a room. Terminal raws are uniformly bounded on
the planned ordinary room. Bounded background jets and the ambient normalization
exponential supply the remaining factors. A finite sum of the constants gives the
cutoff and join scale-domination clauses at a common threshold. The differentiated
bounds retain that threshold, and their cutoff source provenance supplies the guarded
entering-exceptional costs.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–313`. -/
/-- Differentiated bounds with source cross control on the frame overlay of a refined request,
with every ready column after the path start safe.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
private theorem layer_overlayRawBounds (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) :
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      ∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget := by
  let W := (layerRequestPlan X C hC A word R').working
  let P := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ : PacketRequest m n k b := { R' with
    taylorOrder := O.taylorOrder
    safeIntervalLength := O.safeIntervalLength
    safeIntervalLength_positive := O.safeIntervalLength_positive
    collarWindowConstant := O.collarWindowConstant
    collarWindowConstant_positive := O.collarWindowConstant_positive
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  let Q := (layerRequestPlan X C hC A word R₀).working
  have hOtaylor : 1 ≤ O.taylorOrder := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
    exact (layerRequestPlan_taylorOrder X C hC A word R').trans hTaylor
  have hQ : Q = { W with
      taylorOrder := O.taylorOrder
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive
      backstep := O.backstep
      backstep_positive := O.backstep_positive } := by
    simpa only [max_eq_left hOtaylor] using
      layerRequestPlan_columnControls X C hC A word R' O
  have hQP : Q.Refines P := by
    rw [hQ]
    rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, _, hsmall, hlarge⟩
    exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
      fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
  have htaylor : Q.taylorOrder = P.taylorOrder := by rw [hQ]; rfl
  let Tq := T'.weaken hQP htaylor
  have windowQ : PacketFamilyCoverage Tq (fun i => (seed i).weaken hQP) := by
    obtain ⟨H, expr, covered⟩ := window
    exact ⟨H, expr, covered⟩
  have hEq : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      (Tq.test i) ((seed i).weaken hQP) ((E' i).weaken hQP) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hgrowth := layer_eventualGrowth X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq
  have hextra : EventuallyInThreshold Tq (fun _ H =>
      ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons) :=
    ⟨0, Hextra, hHextra, fun _ _ _ h => h⟩
  obtain ⟨raw, htr, hevery, hretained⟩ := exists_rawPacketBounds_planned Tq
    (fun i => (E' i).weaken hQP)
    (fun i sign r _ => chartNormalization ((E' i).weaken hQP) sign r)
    (layerRequestPlan X C hC A word R₀).truncation
    (eventually_scale_large Tq)
    (eventuallyInThreshold_mono hgrowth fun _ _ h =>
      ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (layer_eventualTransitions X C hC A word R₀ Tq
      (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq windowQ)
    (layer_eventualSources X C hC A word R₀ Tq
      (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT
      (fun i => RequestBoundsRestriction.chartRooms_weaken hQP
        (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO) ( hrooms i))) hEq windowQ)
    _ (eventuallyInThreshold_and Tq
      (eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2) hextra)
  have hlabels : Q.labels = P.labels := by rw [hQ]; rfl
  have hwords : Q.derivatives = P.derivatives := by rw [hQ]; rfl
  have htransitions : Q.transitions = P.transitions := by rw [hQ]; rfl
  have hnormalizations : Q.normalizations = P.normalizations := by rw [hQ]; rfl
  have hinterval : Q.safeIntervalLength = P.safeIntervalLength := by rw [hQ]; rfl
  have hcollar : Q.collarWindowConstant = P.collarWindowConstant := by rw [hQ]; rfl
  have hback : Q.backstep = P.backstep := by rw [hQ]; rfl
  obtain ⟨bounds, _, hthreshold, hbounds, htrunc⟩ := rawPacketBounds_unweaken_truncation hQP htaylor hlabels hwords
    htransitions hnormalizations hinterval hcollar hback
      (by rw [hQ]; rfl) T' E' raw
  exact ⟨bounds, hbounds hevery, by simpa only [hthreshold] using hretained,
    fun t ht => (htrunc t ht).trans (htr t _)⟩

/-- Completion of raw overlay bounds with differentiated chart bounds and their source cross control.
Source: `07-regular.tex:511–641`; `03-separation.tex:149–204`; `04-calculus.tex:90–158`. -/
private theorem layer_overlayColumnBounds_of_raw (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (mkRaw : ∀ (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) →
      ∃ raw : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
        raw.EveryColumn ∧ (∀ e ∈ H.comparisons, e ∈ raw.threshold.comparisons) ∧
        ∀ t ht, (raw.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) :
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  let W := (layerRequestPlan X C hC A word R').working
  let P := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hlarge : O.ordinary.larger ⊆ W.ordinary.larger := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  have hroom : P.ordinary.larger ⊆ (layerChartExtension A).domain :=
    fun _ hz => layerRequestPlan_chart X C hC A word R' (hlarge hz)
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (layerChartExtension A).background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := layerRequestPlan_background_bounded X C hC A word R'
    exact ⟨M, fun l w hw x hx => hM l w hw x (hlarge hx)⟩
  obtain ⟨Kr, hKr, Hraw, hHraw, hraw⟩ :=
    layer_columnRequested_logJetBound X C hC A word R' O hO T hrooms E' hdom
  obtain ⟨Hcov, hHcov, coverage⟩ := window
  let Hall : RateThreshold m := ⟨Hraw.comparisons ++ Hcov.comparisons⟩
  have listed : ∀ e ∈ Hall.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 :=
    fun e he => (List.mem_append.mp he).elim (hHraw e) (hHcov e)
  obtain ⟨raw, hevery, retained, rawTrunc⟩ := mkRaw Hall listed
  have hretained : ∀ e ∈ Hraw.comparisons, e ∈ raw.threshold.comparisons :=
    fun e he => retained e (List.mem_append_left _ he)
  have cover : ∀ i (z : ℂ), (T'.test i).InWindow raw.threshold z.re →
      (T'.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
    fun i z time => coverage i z ⟨time.1, fun e he => time.2 e (retained e (List.mem_append_right _ he))⟩
  obtain ⟨bounds, transitionTrunc, backgroundTrunc, hsafe, hthreshold, _hnorm, hcut⟩ :=
    exists_chartBounds_of_rawBounds_provenance (layerJet X C hC A word)
    (layerMap_nodes_pos A) T' seed E' hE hroom hjets raw cover
    (layerRequestPlan X C hC A word R').backgroundTruncation
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (layerRequestPlan X C hC A word R').backgroundTruncation_terms
  have hscale := fun (hready : ∀ i u,
      bounds.threshold.Ready (T.test i).path u → Hraw.Ready (T.test i).path u) =>
    layer_columnScaleDomination X C hC A word R' O hO T hrooms seed E' hE hdom
      bounds Kr hKr Hraw hready hraw
  have hready : ∀ i u, bounds.threshold.Ready (T.test i).path u →
      Hraw.Ready (T.test i).path u := by
    intro i u hu e he
    rw [hthreshold] at hu
    exact hu e (hretained e he)
  exact ⟨bounds, ⟨numericalChartFrameEnteringCosts_of_cutoff T' bounds hcut, hscale hready⟩,
    hcut, hsafe hevery, fun t ht => (transitionTrunc t ht).trans (rawTrunc t ht),
    fun l sign j t ht matchAt => backgroundTrunc l sign j t ht matchAt⟩

/-- Raw bounds on the frame overlay, obtained by changing the input plan's column controls and
transporting the exact planned-family bounds back to the overlay.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,159–204`. -/
private theorem layer_overlayColumnBounds (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  exact layer_overlayColumnBounds_of_raw X C hC A word R' O hO ι T hT hrooms seed E' hE window hdom
    (fun H hH => layer_overlayRawBounds X C hC A word R' O hO ι T hT hrooms seed E' hE window H hH)

/-- Differentiated bounds of the layer jet on the frame overlay of a layer plan on every request it refines, with
their cross control, only cutoff sources, every ready column after the path start safe, and the truncations of the plan
on the transitions and on the background transitions.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
theorem layer_overlayColumnBounds_planned (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget :=
  layer_overlayColumnBounds X C hC A word R' O hO ι T hT hrooms seed E' hE window hdom

/-- **Planned column bounds of the layer jet** on every controlled family of every request refined by a layer plan,
at the frame overlay: for every evaluation with chart backgrounds, a re-evaluation with its lifts and chart backgrounds and
bounds with their cross control, only cutoff sources, every ready column after the path start safe, and the source
truncations of the plan on the transitions and on the background transitions.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
theorem layer_chartColumnBounds_planned (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (layerRequestPlan X C hC A word R').working.Refines O) (ι : Type)
    (T : ControlledPacketTests F b O ι) (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hEv : ∀ i, ChartBackgroundEvaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (Ev i)) :
    ∃ Ev' : ∀ i, PacketEvaluation (layerCore X C hC A word) ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
      (∀ i, (Ev' i).lift = (Ev i).lift) ∧
      (∀ i, ChartBackgroundEvaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (Ev' i)) ∧
      ∃ bounds : DifferentiatedPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev',
        NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
        (∀ s : PacketSourceIndex bounds.toUniformPacketBounds, s.term.mechanism.joinIndex = none) ∧
        (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
          SafeColumn (Ev' i) bounds.threshold bounds.constant u) ∧
        (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
        ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  let W := (layerRequestPlan X C hC A word R').working
  let P := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ : PacketRequest m n k b := { R' with
    taylorOrder := O.taylorOrder
    backstep := O.backstep
    backstep_positive := O.backstep_positive
    safeIntervalLength := O.safeIntervalLength
    safeIntervalLength_positive := O.safeIntervalLength_positive
    collarWindowConstant := O.collarWindowConstant
    collarWindowConstant_positive := O.collarWindowConstant_positive }
  let Q := (layerRequestPlan X C hC A word R₀).working
  have hOtaylor : 1 ≤ O.taylorOrder := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
    exact (layerRequestPlan_taylorOrder X C hC A word R').trans hTaylor
  have hQ : Q = { W with
      taylorOrder := O.taylorOrder
      backstep := O.backstep
      backstep_positive := O.backstep_positive
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive } := by
    simpa only [max_eq_left hOtaylor] using
      layerRequestPlan_columnControls X C hC A word R' O
  have hQP : Q.Refines P := by
    rw [hQ]
    rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, hback, hsmall, hlarge⟩
    exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
      fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
  have htaylor : Q.taylorOrder = P.taylorOrder := by rw [hQ]; rfl
  let Tq := T'.weaken hQP htaylor
  have hlarge : O.ordinary.larger ⊆ W.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hroom : P.ordinary.larger ⊆ (layerChartExtension A).domain :=
    fun _ hz => layerRequestPlan_chart X C hC A word R' (hlarge hz)
  obtain ⟨H, expr, raw⟩ := layerJet_coverage X C hC A word R₀ Tq.commonBound
    (max Tq.bufferBound Tq.polylogBound) Tq.geometry_error
  have hc : ∀ i, ChartCovered (layerJet X C hC A word) (T'.test i) H :=
    fun i => RequestBoundsRestriction.chartRawCovered_unweaken (T'.test i) hQP
      (by rw [hQ]; rfl) (by rw [hQ]; rfl) (by rw [hQ]; rfl)
      (raw (Tq.test i).errorFromStart
        (RequestBoundsRestriction.chartRooms_weaken hQP
          (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
            (hrooms i))) (Tq.geometry_bound i)
        ((Tq.buffer_bound i).trans (le_max_left _ _))
        ((Tq.polylog_bound i).trans (le_max_right _ _)) (Tq.errorFromStart_error_le i))
  obtain ⟨whole, lift, _, hwhole⟩ := exists_chartSeed_of_coverage
    (layerJet X C hC A word) (layerMap_nodes_pos A) T' Ev H expr hc hroom
    (layerJet_raw_domain_retag X C hC A word)
  choose seed hseedLift _terminal preserve hseedDom using
    fun i => (whole i).exists_raw_domains_in_retained_rooms_window
  have window : PacketFamilyCoverage T' seed := by
    obtain ⟨H₀, listed, cover⟩ := hwhole
    exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
  choose E' hE _terminal' using fun i => exists_chartReevaluation_with_terminalLift
    (layerJet X C hC A word) (layerMap_nodes_pos A) (T'.test i) (seed i)
    (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
  obtain ⟨bounds, hcross, hcut, hevery, truncations, backgrounds⟩ := layer_overlayColumnBounds X C hC A word R' O hO ι T
    hT hrooms seed E' hE window (by
      intro i sign α z hz
      rw [(hE i).domain] at hz
      obtain ⟨s, j, hj, hz⟩ := hseedDom i sign α z hz
      exact ⟨s, j, hj, (T.test i).weaken_domain_subset
        (PacketRequest.frameOverlay_refines_right hO) hz⟩)
  exact ⟨E', fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
    fun i => ⟨(hEv i).1,
      fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
    bounds, hcross, hcut, hevery, truncations, backgrounds⟩


/-- **Column certificates of the layer jet** on every controlled family of every request refined by a
layer plan, at the frame overlay: every ready column after the path start safe, with bounds carrying
their cross control.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
theorem layer_chartColumnStructure (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    NumericalChartColumnStructure (layerJet X C hC A word) (layerMap_nodes_pos A)
      (layerRequestPlan X C hC A word) := by
  intro R' O hO ι T hT hrooms Ev hEv
  obtain ⟨E', lift, good, bounds, hcross, hcut, hevery, -, -⟩ :=
    layer_chartColumnBounds_planned X C hC A word R' O hO ι T hT hrooms Ev hEv
  exact Or.inl ⟨E', lift, good, bounds, hcross, hcut, hevery⟩

end Hilbert16.OneRateLayers
