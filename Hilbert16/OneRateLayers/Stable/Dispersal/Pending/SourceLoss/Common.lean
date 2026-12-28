import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationLogBound
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FarAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate.NormalizationLogBound
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Separation.JoinEnvelope
/-! # Common scale and threshold bounds for stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The test input at any room point has ordinary part inside the chart ball. -/
theorem input_ordinary_mem_chartBall_stable (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    (Tt : PacketTest F n b (stableRequestPlan X C hC A word R').working)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (Tt.geometry.room sign j).domain) :
    complexOrdinaryPart (Tt.input z) ∈ Metric.ball (complexify b) (stableChartRadius A) := by
  have hbox : Tt.ordinary.value z ∈ stableBoxRoom B (stableChartData A) :=
    (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _)
      (Tt.room_ordinary_range hz).2).1
  have hord : complexOrdinaryPart (Tt.input z) = Tt.ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  rw [hord]
  exact (StableChartData.restrict_ordinaryDomain (stableBaseChartData A)
    (stableChartRadius A) (stableChartRadius_pos A) hbox.1).2

/-- On any room of the controlled family, every retained scale has positive real part,
logarithmic size at most its real part plus one, and real part bounded by the room's own
real scale. -/
theorem retained_scale_sum_le_room_scale_stable {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D)
    {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R' ι)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i)) :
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
      have h := hratio j' (stableChartExtension A) (T.test i) (hrooms i) hsw
        (fun u hu => T.geometry_error_bound i u (by
          rw [← (T.test i).geometry_backstep]; exact hu.le))
        sign' j' z le_rfl hz hratioReady l hj'l
      have hbg := (hrooms i).1 sign' j' z hz
      rw [flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz hbg l,
        flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz hbg j', one_mul] at h
      exact h
  rw [abs_of_nonneg hlpos]
  linarith

/-- On a weighted prefix room, all retained scales are bounded by an arbitrarily small
multiple of the leading modulus plus one beyond a family threshold. -/
theorem stable_retained_scale_loss_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        (stableLeadNode A).val < j.val → j.val ≤ stableInverseIndex A →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        ∀ l : Fin m, j ≤ l →
          |(((T.test i).geometry.determination sign j).scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤
              δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + 1 := by
  obtain ⟨H₁, hH₁, hret⟩ := retained_scale_sum_le_room_scale_stable A T hrooms
  obtain ⟨K₂, H₂, hH₂, hlead⟩ := stable_prefix_lead_modulus_small X C hC A word R' T hrooms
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
