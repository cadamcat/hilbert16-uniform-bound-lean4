import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationLogBound
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FarAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Separation.JoinEnvelope
/-! # Common scale and threshold bounds for regular cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Combining two thresholds whose comparisons belong to the controlled family. -/
theorem append_threshold_comparisons {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R' ι) (H₁ H₂ : RateThreshold m)
    (h₁ : ∀ e ∈ H₁.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    (h₂ : ∀ e ∈ H₂.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) :
    ∀ e ∈ (⟨H₁.comparisons ++ H₂.comparisons⟩ : RateThreshold m).comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

/-- The logarithmic norm is nonnegative. -/
theorem logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left _ _)

/-- A bound on the logarithmic norm gives the exponential bound on the norm. -/
theorem norm_le_exp_of_logPlusNorm {z : ℂ} {s : ℝ}
    (h : logPlusNorm z ≤ s) : ‖z‖ ≤ Real.exp s := by
  unfold logPlusNorm at h
  have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).mp h)

/-- For any positive slope, the logarithmic norm is bounded by that linear multiple of the
norm plus an explicit constant. -/
theorem logPlusNorm_le_mul_norm_add {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    logPlusNorm z ≤ δ * ‖z‖ + (δ + |Real.log δ|) := by
  rw [logPlusNorm]
  let x : ℝ := max 1 ‖z‖
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := one_pos.trans_le hx1
  have hle : x ≤ 1 + ‖z‖ := max_le (by linarith [norm_nonneg z]) (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hδ hx0)
  rw [Real.log_mul hδ.ne' hx0.ne'] at hlog
  have habs : -Real.log δ ≤ |Real.log δ| := neg_le_abs _
  have hmul : δ * x ≤ δ * (1 + ‖z‖) := mul_le_mul_of_nonneg_left hle hδ.le
  linarith

/-- The test input at any room point has ordinary part inside the chart ball. -/
theorem input_ordinary_mem_chartBall (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    (Tt : PacketTest F n b (layerRequestPlan X C hC A word R').working)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (Tt.geometry.room sign j).domain) :
    complexOrdinaryPart (Tt.input z) ∈ Metric.ball (complexify b) (layerChartRadius A) := by
  have hbox : Tt.ordinary.value z ∈ layerBoxRoom B (layerChartData A) :=
    (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _)
      (Tt.room_ordinary_range hz).2).1
  have hord : complexOrdinaryPart (Tt.input z) = Tt.ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  rw [hord]
  exact (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
    (layerChartRadius A) (layerChartRadius_pos A) hbox.1).2

/-- On any room of the controlled family, every retained scale has positive real part,
logarithmic size at most its real part plus one, and real part bounded by the room's own
real scale. -/
theorem retained_scale_sum_le_room_scale {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D)
    {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R' ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) :
    ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (H : RateThreshold m), (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
        ∀ (i : ι) (sign' : Bool) (j' l : Fin m), j' ≤ l →
          ∀ z, z ∈ ((T.test i).geometry.room sign' j').domain →
            H.Ready (T.test i).path z.re →
            0 ≤ (((T.test i).geometry.determination sign' j').scale j' z).re ∧
            |(((T.test i).geometry.determination sign' j').scale l z).re| +
              logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                2 * (((T.test i).geometry.determination sign' j').scale j' z).re + 1 := by
  classical
  choose Hratio hHratio hratio using fun j' : Fin m =>
    chart_ratio_dominance (n := n) (b := b) (C := D) j' 1 zero_le_one T.geometry_error
  let Hbase : RateThreshold m :=
    ⟨(List.finRange m).flatMap fun j' => (Hratio j').comparisons⟩
  have hbase : ∀ e ∈ Hbase.comparisons, ChartComparison e := by
    intro e he
    obtain ⟨j', _, hj'⟩ := List.mem_flatMap.mp he
    exact hHratio j' e hj'
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds zero_lt_one))
  obtain ⟨Y, hY1, hY⟩ := PrefixLeadModulus.buffered_exp_dominates_sqrt T.bufferBound
    1 0 2 0 zero_lt_one (by norm_num)
  obtain ⟨L, hL1, hlevels⟩ := PrefixLeadModulus.common_level [Y, Real.exp U]
  let H₀ := raiseComparisonThreshold Hbase T.threshold L
  refine ⟨H₀, PrefixLeadModulus.raised_expressions T Hbase hbase L, ?_⟩
  intro H hH i sign' j' l hjl z hz hready
  let P := (T.test i).path
  let G := (T.test i).geometry
  let Det := G.determination sign' j'
  have hready₀ : H₀.Ready P z.re := fun c hc => hready c (hH c hc)
  have hpos : ∀ x : Fin m, j' ≤ x → 0 < (Det.scale x z).re := by
    intro x hjx
    have hLpos := G.reference_positive sign' j' x z.re hz.1
    exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).trans_le
      (G.retained_buffer sign' j' x z hjx hz)
  have hj'pos : 0 ≤ (Det.scale j' z).re := (hpos j' le_rfl).le
  have hlpos : 0 ≤ (Det.scale l z).re := (hpos l hjl).le
  refine ⟨hj'pos, ?_⟩
  have hu : G.commonStart < z.re := by
    simpa only [(T.test i).geometry.common_start] using hz.1
  have hpath : P.start < z.re := G.path_start.trans_lt hu
  have hlog (x : Fin m) : L ≤ P.referenceLog x z.re :=
    PrefixLeadModulus.raised_ready_log T Hbase hready₀ x
  have he1 : G.error.value z.re ≤ 1 := by
    have hlast := hlog P.smallestNode
    rw [P.smallest_log z.re hpath] at hlast
    have hEU : Real.exp U ≤ Real.exp z.re :=
      (hlevels (Real.exp U) (by simp)).trans hlast
    have huU : U ≤ z.re := Real.exp_le_exp.mp hEU
    exact (T.geometry_error_bound i _ ((T.test i).cut_le_re_of_mem_room hz)).trans (hU _ huU)
  let y := P.referenceLog l z.re
  have hyY : Y ≤ y := (hlevels Y (by simp)).trans (hlog l)
  have hy1 : 1 ≤ y := hY1.trans hyY
  have hyexp : y ≤ 2 * Real.exp (y / 2) := by
    have h := Real.add_one_le_exp (y / 2)
    linarith
  have hdom : 2 * Real.exp (y / 2) ≤ Real.exp y / (1 + y) ^ T.bufferBound := by
    have h := hY y hyY
    rwa [add_zero, one_mul, sub_zero] at h
  have hpow : (1 + y) ^ G.bufferPower ≤ (1 + y) ^ T.bufferBound :=
    pow_le_pow_right₀ (by linarith) (T.buffer_bound i)
  have hbuf : Real.exp y / (1 + y) ^ T.bufferBound ≤ (Det.scale l z).re := by
    calc Real.exp y / (1 + y) ^ T.bufferBound
        ≤ Real.exp y / (1 + y) ^ G.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
      _ ≤ (Det.scale l z).re := G.retained_buffer sign' j' l z hjl hz
  have hy_le_re : y ≤ (Det.scale l z).re := by linarith
  have hang := (abs_le.mp (G.angular_real sign' j' l z hjl hz)).2
  have hlog_re : (Det.logarithm l z).re ≤ (Det.scale l z).re + 1 := by
    dsimp only [Det, y] at hy_le_re hang ⊢
    linarith
  have hlogPlus : logPlusNorm (Det.scale l z) ≤ (Det.scale l z).re + 1 := by
    rw [logPlusNorm]
    have hnorm : ‖Det.scale l z‖ ≤ Real.exp ((Det.scale l z).re + 1) := by
      rw [BandDetermination.scale, Complex.norm_exp]
      exact Real.exp_le_exp.mpr hlog_re
    have h1 : (1 : ℝ) ≤ Real.exp ((Det.scale l z).re + 1) :=
      Real.one_le_exp (by linarith)
    have hmax : max 1 ‖Det.scale l z‖ ≤ Real.exp ((Det.scale l z).re + 1) :=
      max_le h1 hnorm
    calc Real.log (max 1 ‖Det.scale l z‖)
        ≤ Real.log (Real.exp ((Det.scale l z).re + 1)) :=
          Real.log_le_log (by positivity) hmax
      _ = (Det.scale l z).re + 1 := Real.log_exp _
  have hre_le : (Det.scale l z).re ≤ (Det.scale j' z).re := by
    rcases eq_or_lt_of_le hjl with rfl | hj'l
    · exact le_rfl
    · have hbaseReady : Hbase.Ready P z.re :=
        raiseComparisonThreshold_ready_base hready₀
      have hratioReady : (Hratio j').Ready P z.re := by
        intro c hc
        exact hbaseReady c (List.mem_flatMap.mpr ⟨j', List.mem_finRange j', hc⟩)
      have hsw : (1 : ℝ) ≤ G.sideWeight := by linarith [G.sideWeight_large]
      have h := hratio j' (layerChartExtension A) (T.test i) (hrooms i) hsw
        (fun u hu => T.geometry_error_bound i u (by
          rw [← (T.test i).geometry_backstep]; exact hu.le))
        sign' j' z le_rfl hz hratioReady l hj'l
      have hbg := (hrooms i).1 sign' j' z hz
      rw [flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz hbg l,
        flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz hbg j', one_mul] at h
      exact h
  rw [abs_of_nonneg hlpos]
  linarith

/-- On a weighted prefix room, all retained scales are bounded by an arbitrarily small
multiple of the leading modulus plus one beyond a family threshold. -/
theorem layer_retained_scale_loss_eventually (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        (layerLeadNode A).val < j.val → j.val ≤ layerInverseIndex A →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        ∀ l : Fin m, j ≤ l →
          |(((T.test i).geometry.determination sign j).scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤
              δ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ + 1 := by
  obtain ⟨H₁, hH₁, hret⟩ := retained_scale_sum_le_room_scale A T hrooms
  obtain ⟨K₂, H₂, hH₂, hlead⟩ := layer_prefix_lead_modulus_small X C hC A word R' T hrooms
    (δ / 2) (half_pos hδ)
  refine ⟨K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩,
    append_threshold_comparisons T H₁ H₂ hH₁ hH₂, ?_⟩
  intro K' H hK' hH i sign j z hlead_j hσ hz hready l hjl
  have hH₁' : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hH₂' : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ he)
  have h1 := (hret H hH₁' i sign j l hjl z hz hready).2
  have h2 := hlead K' H hK' hH₂' i sign j z hlead_j hσ hz hready
  linarith

end Hilbert16.OneRateLayers
