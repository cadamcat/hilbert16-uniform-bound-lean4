import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExtractDomain
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Pointwise
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Separation.JoinEnvelope
/-! # Stable prefix inputs on controlled rooms -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- One threshold supplies the prefix domain and all late argument bounds on every room. -/
theorem room_domain
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i)) :
    ∃ H_dom_all : RateThreshold m,
      (∀ e ∈ H_dom_all.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        z ∈ ((T.test i).geometry.room sign j).domain →
        H_dom_all.Ready (T.test i).path z.re →
        let T' := T.test i
        let x₀ := T'.input z
        let L := T'.path.referenceLog j z.re
        let s := ((T'.geometry.determination sign j).scale j z).re
        let W := Real.exp (L + 1)
        let K_buf := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
        1 ≤ W ∧ 0 ≤ s ∧ 1 ≤ K_buf * s ∧ W ≤ Real.exp (K_buf * s) ∧
          x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val ∧
          (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) ∧
          (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) ∧
          (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
            ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) := by
  classical
  let Rq := (stableRequestPlan X C hC A word R').working
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans (ball_stableChartRadius A)
  obtain ⟨K₀_clk, hK₀_clk⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  obtain ⟨K₁_fac, hK₁_fac⟩ := exists_stableFactor_restrict_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  have hroom : ∀ (Tt : PacketTest F n b Rq) sign (j : Fin m) z,
      z ∈ (Tt.geometry.room sign j).domain →
        Tt.ordinary.value z ∈ stablePlanRoom X C hC A word
          (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working :=
    fun Tt sign j z hz => fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _) ((Tt.room_ordinary_range hz).2)
  have hop : ∀ (Tt : PacketTest F n b Rq) z,
      complexOrdinaryPart (Tt.input z) = Tt.ordinary.value z := fun Tt z => by
    funext q
    simp [complexOrdinaryPart, PacketTest.input]
  have hK₀' : ∀ w ∈ (stableChartData A).ordinaryDomain,
      ‖(stableChartData A).clock.value w‖ ≤ max K₀_clk 0 :=
    fun w hw => (hK₀_clk w hw).trans (le_max_left _ _)
  let δ_pres : ℝ := 1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + max K₀_clk 0))
  have hsum_ratio_nonneg : 0 ≤ ∑ l : Fin m, |stableRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ_pres_pos : 0 < δ_pres := by
    dsimp [δ_pres]
    have : 0 ≤ max K₀_clk 0 := le_max_right _ _
    positivity
  have hδ_pres_le1 : δ_pres ≤ 1 := by
    dsimp [δ_pres]
    rw [div_le_one (by have : 0 ≤ max K₀_clk 0 := le_max_right _ _; linarith)]
    have : 0 ≤ max K₀_clk 0 := le_max_right _ _
    linarith
  let p_max : ℕ := max T.bufferBound T.polylogBound
  obtain ⟨H_pres, hH_pres_chart, hH_pres⟩ := presentation_argument_small
    (stablePresentation X C word (stableChartData A) 0 0) Rq K₁_fac
    (fun Tt sign j z hz t => hK₁_fac _ (hroom Tt sign j z hz).1.1 t)
    (fun t h => ((le_stablePresentationSideWeight A t h).trans
      (le_add_of_nonneg_left (stablePlanSideWeight_nonneg A))).trans
        (stableRequestPlan_sideWeight X C hC A word R'))
    T.commonBound p_max T.geometry_error hδ_pres_pos
  have h_dom_ex : ∀ j : Fin m,
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ {R'' : PacketRequest m n k b} (Ev : FlagChartExtension D) (Tt : PacketTest F n b R''),
          ChartTestRooms Ev Tt → 1 ≤ Tt.geometry.sideWeight →
          (∀ u, Tt.geometry.commonStart < u → Tt.geometry.error.value u ≤ T.geometry_error.value u) →
          ∀ sign (j' : Fin m) z, j' ≤ j → z ∈ (Tt.geometry.room sign j').domain →
            H.Ready Tt.path z.re → ∀ l, j < l →
              1 * (flagScales Ev (Tt.input z) l).re ≤ (flagScales Ev (Tt.input z) j).re :=
    fun j => chart_ratio_dominance (C := D) j 1 zero_le_one T.geometry_error
  choose H_dom hH_dom_chart hH_dom using h_dom_ex
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds one_pos))
  let H_chart : RateThreshold m :=
    ⟨H_pres.comparisons ++ (List.finRange m).flatMap (fun j => (H_dom j).comparisons)⟩
  have hH_chart : ∀ e ∈ H_chart.comparisons, ChartComparison e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_pres_chart e he
    · obtain ⟨j, -, hej⟩ := List.mem_flatMap.mp he
      exact hH_dom_chart j e hej
  let H_dom_all : RateThreshold m :=
    raiseComparisonThreshold H_chart T.threshold (max 1 (Real.exp U))
  refine ⟨H_dom_all, PrefixLeadModulus.raised_expressions T H_chart hH_chart (max 1 (Real.exp U)), ?_⟩
  intro i sign j z hzRoom hready
  let T' := T.test i
  let x₀ := T'.input z
  let L := T'.path.referenceLog j z.re
  let s := ((T'.geometry.determination sign j).scale j z).re
  let W := Real.exp (L + 1)
  let K_buf := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
  have hready_chart : H_chart.Ready T'.path z.re :=
    raiseComparisonThreshold_ready_base hready
  have hready_pres : H_pres.Ready T'.path z.re :=
    fun e he => hready_chart e (List.mem_append_left _ he)
  have hready_dom : (H_dom j).Ready T'.path z.re :=
    fun e he => hready_chart e (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, he⟩))
  have hL1 : 1 < L := T'.geometry.reference_positive sign j j z.re hzRoom.1
  have hL0 : 0 ≤ L := by linarith
  have hW1 : 1 ≤ W := Real.one_le_exp (by linarith)
  have hret_j : Real.exp L / (1 + L) ^ T'.geometry.bufferPower ≤ s :=
    T'.geometry.retained_buffer sign j j z le_rfl hzRoom
  have hpow_buf : (1 + L) ^ T'.geometry.bufferPower ≤ (1 + L) ^ T.bufferBound :=
    pow_le_pow_right₀ (by linarith) (T.buffer_bound i)
  have hret_bound : Real.exp L / (1 + L) ^ T.bufferBound ≤ s :=
    (div_le_div_of_nonneg_left (Real.exp_pos L).le (pow_pos (by linarith) _) hpow_buf).trans hret_j
  have hs0 : 0 ≤ s :=
    (div_pos (Real.exp_pos L) (pow_pos (by linarith) _)).le.trans hret_bound
  have h1L_le : 1 + L ≤ K_buf * s :=
    (roomKernel% one_add_le_factorial_mul_scale) T.bufferBound hL0 hret_bound
  have h1_le_Kbuf_s : 1 ≤ K_buf * s := by linarith
  have hW_le_exp : W ≤ Real.exp (K_buf * s) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsmall_arg : ∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
      ‖(stablePresentation X C word (stableChartData A) 0 0).argument t x₀‖ ≤ δ_pres :=
    fun t ht => hH_pres (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _))
      ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i) sign j z hzRoom hready_pres t ht
  have hx₀_box : complexOrdinaryPart x₀ ∈ stableBoxRoom B (stableChartData A) := by
    rw [hop]
    exact (hroom T' sign j z hzRoom).1
  have hx₀_extract : x₀ ∈ (stablePresentation X C word (stableChartData A) 0 0).extractDomain j.val :=
    stablePresentation_mem_extractDomain X C word (stableChartData A) j.val (K₀ := max K₀_clk 0)
      hx₀_box (by rw [hop]; exact hK₀' _ (hroom T' sign j z hzRoom).1.1) hsmall_arg
  have hmargin : 0 ≤ stableBoxMargin B A := le_max_left 0 _
  have hx₀_dom : x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val :=
    ⟨hx₀_extract, stableBoundedBox_mono (by linarith) (by linarith) hx₀_box.2⟩
  have hlate : ∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
      ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W := by
    intro t ht
    have hpt : ((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t =
        (stablePresentation X C word (stableChartData A) 0 0).argument t x₀ := by
      simp only [FlagPresentation.pointAt]
      rw [if_neg ht]
    rw [hpt]
    exact (hsmall_arg t ht).trans (hδ_pres_le1.trans hW1)
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      (stableChartExtension A).background (T'.ordinary.value z) l :=
    (hrooms i).1 sign j z hzRoom
  have hscaleEq : ∀ l, flagScales (stableChartExtension A) x₀ l =
      (T'.geometry.determination sign j).scale l z :=
    fun l => flagScales_input_eq_scale (stableChartExtension A) T' hzRoom hbg l
  have hpath : T'.path.start < z.re := path_start_lt_of_band_mem T'.geometry hzRoom
  have herr1 : T'.geometry.error.value z.re ≤ 1 := by
    have hlast := PrefixLeadModulus.raised_ready_log T H_chart hready T'.path.smallestNode
    rw [T'.path.smallest_log z.re hpath] at hlast
    have hEU : Real.exp U ≤ Real.exp z.re := (le_max_right 1 _).trans hlast
    exact (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hzRoom)).trans
      (hU z.re (Real.exp_le_exp.mp hEU))
  have hscaleNorm : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W := by
    intro l hjl
    rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
    have hLl : T'.path.referenceLog l z.re ≤ L := by
      rcases eq_or_lt_of_le hjl with rfl | hlt
      · exact le_rfl
      · have hgap := PrefixLeadModulus.raised_ready_gap T H_chart hready j l hlt
        have h1 : 1 ≤ T'.path.referenceLog j z.re - T'.path.referenceLog l z.re :=
          (le_max_left 1 _).trans hgap
        linarith
    have hang := T'.geometry.angular_real sign j l z hjl hzRoom
    have h1 : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
      linarith [(abs_le.mp hang).2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hscaleRe : ∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    have hret_l := T'.geometry.retained_buffer sign j l z hjl hzRoom
    have hpos_l : 0 < (flagScales (stableChartExtension A) x₀ l).re := by
      rw [hscaleEq l]
      refine lt_of_lt_of_le ?_ hret_l
      have href := T'.geometry.reference_positive sign j l z.re hzRoom.1
      exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    rw [abs_of_pos hpos_l]
    rcases eq_or_lt_of_le hjl with rfl | hlt
    · rw [hscaleEq j]
    · have hsw1 : 1 ≤ T'.geometry.sideWeight := by
        linarith [T'.geometry.sideWeight_large]
      have hdom := hH_dom j (stableChartExtension A) T' (hrooms i) hsw1
        (fun u hu => T.geometry_error_bound i u (by
          rw [← (T.test i).geometry_backstep]; exact hu.le))
        sign j z le_rfl hzRoom hready_dom l hlt
      rw [one_mul, hscaleEq j] at hdom
      exact hdom
  exact ⟨hW1, hs0, h1_le_Kbuf_s, hW_le_exp, hx₀_dom, hscaleNorm, hscaleRe, hlate⟩


end Hilbert16.OneRateLayers.StableWeightedDefect
