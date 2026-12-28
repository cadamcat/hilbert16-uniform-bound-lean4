import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Pending.SourceLoss.RoomSeparation
import Hilbert16.OneRateLayers.Pending.SourceLoss.ScaleLoss
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Separation.CollarPhases
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
/-! # Eventual logarithmic losses of stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- For any positive scalar `c`, the logarithmic norm `log⁺ ‖x‖` is bounded by `c ‖x‖` plus an
explicit constant depending only on `c`. -/
private theorem logPlusNorm_le_mul_norm_add_const (x : ℂ) {c : ℝ} (hc : 0 < c) :
    logPlusNorm x ≤ c * ‖x‖ + (c + |Real.log c|) := by
  unfold logPlusNorm
  set y := max 1 ‖x‖
  have hy1 : 1 ≤ y := le_max_left 1 ‖x‖
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hy_le : y ≤ 1 + ‖x‖ := max_le (by linarith [norm_nonneg x]) (by linarith)
  have hlog_mul : Real.log (y * c) = Real.log y + Real.log c := Real.log_mul hy0.ne' hc.ne'
  have hlog_le : Real.log (y * c) ≤ y * c - 1 := Real.log_le_sub_one_of_pos (mul_pos hy0 hc)
  have hcy : c * y ≤ c * (1 + ‖x‖) := mul_le_mul_of_nonneg_left hy_le hc.le
  have habs : -|Real.log c| ≤ Real.log c := neg_abs_le (Real.log c)
  linarith

/-- Above the lower edge of the good collar of a band room, the cosine of the owning phase is at
most a fixed multiple of `ε_j / Λ_j`. -/
private theorem owning_cos_le_from_lower_collar {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain)
    (hlow : (geometry.room sign j).good z.re - (geometry.room sign j).collarWidth z.re ≤
      signedHeight sign z)
    (herror : geometry.error.value z.re ≤ 1 / 2) :
    Real.cos (((geometry.determination sign j).logarithm j z).im) ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / P.rate j z.re) := by
  set u := z.re
  set v := signedHeight sign z
  have hv : atHeight sign u v ∈ (geometry.room sign j).domain := by
    simpa only [u, v, atHeight_signedHeight] using hz
  have hu : (geometry.room sign j).start < u := hz.1
  have hΛ := geometry.rates_positive sign j u hu
  have hε := geometry.epsilon_positive j
  have hπ := Real.pi_pos
  have hC := geometry.constant_positive
  set Λ := P.rate j u
  set err := geometry.error.value u
  have herr0 : 0 ≤ err := geometry.error.nonnegative u
  set good := (geometry.room sign j).good u
  set collar := (geometry.room sign j).collarWidth u
  have hsmall := (geometry.room sign j).collar_small u hu
  have hcollar0 := (geometry.room sign j).collar_positive u hu
  have hcollarup := geometry.collar_width_upper sign j u hu
  have hordered := (geometry.room sign j).ordered u hu
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (geometry.room sign j) hu)
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hv
  set φg := signedPhase geometry sign j j u good with hφg
  have hφgmem : 0 < φg ∧ φg < Real.pi / 2 := geometry.good_phase sign j u hu
  have hcosg : Real.cos φg = geometry.epsilon j / Λ := by
    rw [hφg, cos_signedPhase]; exact geometry.good_equation sign j u hu
  have hy : Real.pi / 2 - φg ≤ Real.pi / 2 * (geometry.epsilon j / Λ) := by
    have hsin : Real.sin (Real.pi / 2 - φg) = geometry.epsilon j / Λ := by
      rw [Real.sin_pi_div_two_sub, hcosg]
    have h := Real.mul_le_sin (by linarith) (by linarith : Real.pi / 2 - φg ≤ Real.pi / 2)
    rw [hsin] at h
    have h2 : 2 / Real.pi * (Real.pi / 2 - φg) * (Real.pi / 2) = Real.pi / 2 - φg := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith
  set w := min v good with hw
  have hwmem : w ∈ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) := by
    constructor
    · rcases le_total v good with h | h
      · rw [hw, min_eq_left h]; exact hvmem.2.1
      · rw [hw, min_eq_right h]; exact hgoodmem.2.1
    · exact (min_le_right _ _).trans_lt hgoodmem.2.2
  have hwv : w ≤ v := min_le_left _ _
  have hwg : w ≤ good := min_le_right _ _
  have hgw : good - w ≤ collar := by
    rcases le_total v good with h | h
    · rw [hw, min_eq_left h]; linarith
    · rw [hw, min_eq_right h]; linarith
  have hmono := (signedPhase_strictMonoOn geometry hu le_rfl (by linarith)).monotoneOn
  have hφw : signedPhase geometry sign j j u w ≤ signedPhase geometry sign j j u v :=
    hmono hwmem ⟨hvmem.2.1, hvmem.2.2⟩ hwv
  have hmv := signedPhase_sub_le geometry (l := j) hu le_rfl hwmem ⟨hgoodmem.2.1, hgoodmem.2.2⟩ hwg
  have hcollarphase : Λ * (1 + err) * (good - w) ≤ 3 / 2 * geometry.constant *
      (geometry.epsilon j / Λ) := by
    have h1 : Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * collar := by
      have hgw0 : 0 ≤ good - w := by linarith
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + err ≤ 3 / 2) hΛ.le
      calc Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * (good - w) :=
            mul_le_mul_of_nonneg_right this hgw0
        _ ≤ Λ * (3 / 2) * collar := mul_le_mul_of_nonneg_left hgw (by positivity)
    have h2 : Λ * (3 / 2) * collar ≤ Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) :=
      mul_le_mul_of_nonneg_left hcollarup (by positivity)
    have h3 : Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) =
        3 / 2 * geometry.constant * (geometry.epsilon j / Λ) := by field_simp
    linarith
  have hφv_low : Real.pi / 2 - signedPhase geometry sign j j u v ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / Λ) := by
    linarith
  have hφv_high : signedPhase geometry sign j j u v < Real.pi / 2 := by
    rcases le_total good v with h | h
    · exact (signedPhase_mem_first_quadrant_of_ge_good geometry hu ⟨h, hvmem.2.2⟩
        (by linarith)).2
    · exact (hmono ⟨hvmem.2.1, hvmem.2.2⟩ ⟨hgoodmem.2.1, hgoodmem.2.2⟩ h).trans_lt hφgmem.2
  have hcos : Real.cos (((geometry.determination sign j).logarithm j (atHeight sign u v)).im) =
      Real.sin (Real.pi / 2 - signedPhase geometry sign j j u v) := by
    rw [← cos_signedPhase, Real.sin_pi_div_two_sub]
  rw [atHeight_signedHeight] at hcos
  rw [hcos]
  exact (Real.sin_le (by linarith)).trans hφv_low

/-- Current scales in every room containing an active cutoff point have an eventual loss bound.
For later rooms use the leading comparison and angular bounds only on retained nodes.
Earlier disjoint rooms are excluded by a gap cut; the leading-room overlap uses the
fringe quotient, including its small real part.
Source: `07-regular.tex:519–524`; `04-calculus.tex:455–489`. -/
theorem stable_scale_loss_containing_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (sign' : Bool) (j' l : Fin m), j' ≤ l →
            z ∈ ((T.test i).geometry.room sign' j').domain →
              |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                  δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
  classical
  let W := (stableRequestPlan X C hC A word R').working
  let r₀ : Fin m := stableLeadNode A
  have hm_pos : 0 < m := stableMap_nodes_pos A
  obtain ⟨H_sep, hH_sep_expr, hH_sep⟩ := chart_roomSeparation (stableChartExtension A) T hrooms
  obtain ⟨K_ret, H_ret, hH_ret_expr, hH_ret⟩ :=
    stable_retained_scale_loss_eventually X C hC A word R' T hrooms δ hδ
  set M : ℝ := T.commonBound
  have hM0 : 0 < M := T.commonBound_positive
  set Emax : ℝ := ∑ l : Fin m, max 0 (W.maximumJoinEpsilon l)
  have hEmax0 : 0 ≤ Emax := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hπ := Real.pi_pos
  set K_phase : ℝ := Real.pi / 2 + 3 / 2 * M with hK_phase
  have hK_phase0 : 0 < K_phase := by positivity
  set g_fringe : ℝ := 2 * K_phase * Emax * M / δ + 1 with hg_fringe
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, T.geometry_error.value u ≤ 1 / 2 :=
    Filter.eventually_atTop.mp
      (T.geometry_error.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  let e₀ : RateExpression m × ℝ := (RateExpression.logarithm last, max (Real.exp u₁) g_fringe)
  let H_fringe : RateThreshold m := ⟨e₀ :: allGapComparisons m 1⟩
  have hH_fringe_expr : ∀ e ∈ H_fringe.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    simp only [H_fringe, List.mem_cons] at he
    rcases he with rfl | he
    · obtain ⟨t, ht, ht1⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, ht1.symm⟩
    · obtain ⟨a', c', hac, rfl⟩ := mem_allGapComparisons.mp he
      obtain ⟨t, ht, ht1⟩ := T.gap_comparisons a' c' hac
      exact ⟨t, ht, ht1.symm⟩
  let K_fringe : ℝ := δ / 2 + |Real.log (δ / 2)|
  let K₀ : ℝ := max 1 (max K_ret K_fringe)
  refine ⟨K₀, ⟨H_sep.comparisons ++ (H_ret.comparisons ++ H_fringe.comparisons)⟩,
    append_threshold_comparisons T H_sep ⟨H_ret.comparisons ++ H_fringe.comparisons⟩ hH_sep_expr
      (append_threshold_comparisons T H_ret H_fringe hH_ret_expr hH_fringe_expr), ?_⟩
  intro K H hK hH i sign j α _hlabel hprefix hσ z hz hready sign' j' l hj'l hz'
  have hH_sep_sub : ∀ e ∈ H_sep.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hH_ret_sub : ∀ e ∈ H_ret.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_left _ he))
  have hH_fringe_sub : ∀ e ∈ H_fringe.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_right _ he))
  have hr₀j : r₀.val < j.val := hprefix.2.2
  have hj_pos : 0 < j.val := by omega
  obtain ⟨hsign, hjj'⟩ := hH_sep H hH_sep_sub i sign sign' j j' hj_pos z hz hz' hready
  have hr₀j' : r₀.val ≤ j'.val := by omega
  have hr₀l : r₀.val ≤ l.val := le_trans hr₀j' (Fin.le_def.mp hj'l)
  have h1_le_K : 1 ≤ K := le_trans (le_max_left 1 (max K_ret K_fringe)) hK
  have hK_fringe_le : K_fringe ≤ K :=
    le_trans (le_trans (le_max_right K_ret K_fringe) (le_max_right 1 (max K_ret K_fringe))) hK
  rcases lt_or_eq_of_le hr₀l with hr₀l_lt | hr₀l_eq
  · rcases le_or_gt j l with hjl | hlj
    · have hscale_eq :
          ((T.test i).geometry.determination sign' j').scale l z =
            ((T.test i).geometry.determination sign j).scale l z := by
        rw [← flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz'
          ((hrooms i).1 sign' j' z hz') l]
        exact flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz
          ((hrooms i).1 sign j z hz) l
      rw [hscale_eq]
      have hbound := hH_ret K_ret H le_rfl hH_ret_sub i sign j z hr₀j hσ hz hready l hjl
      linarith
    · have hj'_lt_j : j'.val < j.val := lt_of_le_of_lt (Fin.le_def.mp hj'l) (Fin.lt_def.mp hlj)
      have hj'_eq_l : j'.val = l.val := by
        have := Fin.le_def.mp hj'l
        have := Fin.lt_def.mp hlj
        omega
      have hr₀j'_lt : r₀.val < j'.val := by omega
      have hj'σ : j'.val ≤ stableInverseIndex A := by omega
      have hbound := hH_ret K_ret H le_rfl hH_ret_sub i sign' j' z hr₀j'_lt hj'σ hz' hready l hj'l
      linarith
  · have hj'_eq_r₀ : j' = r₀ := Fin.ext (by have := Fin.le_def.mp hj'l; omega)
    have hl_eq_r₀ : l = r₀ := Fin.ext hr₀l_eq.symm
    subst sign' j' l
    set P := (T.test i).path
    set geom := (T.test i).geometry
    set u := z.re
    have hcs : geom.commonStart < u := by
      have h1 := hz.1
      rwa [geom.common_start] at h1
    have hstart : P.start < u := lt_of_le_of_lt geom.path_start hcs
    have hlast : P.smallestNode = last := by
      apply Fin.ext
      have := P.smallest_last
      simp only [last]
      omega
    have hLlast : P.referenceLog last u = Real.exp u := by
      rw [← hlast]; exact P.smallest_log u hstart
    have he₀ : max (Real.exp u₁) g_fringe ≤ Real.exp u := by
      have h := hready e₀ (hH_fringe_sub e₀ List.mem_cons_self)
      change max (Real.exp u₁) g_fringe ≤ P.referenceLog last u at h
      rwa [hLlast] at h
    have hu₁u : u₁ ≤ u := Real.exp_le_exp.mp ((le_max_left _ _).trans he₀)
    have herr : geom.error.value u ≤ 1 / 2 :=
      (T.geometry_error_bound i u (by
        rw [← (T.test i).geometry_backstep]; exact hcs.le)).trans (hu₁ u hu₁u)
    have hgap1 : ∀ a' c' : Fin m, a' < c' → 1 ≤ P.referenceLog a' u - P.referenceLog c' u := by
      intro a' c' hac
      have hmem : ((gapExpression a' c', (1 : ℝ)) : RateExpression m × ℝ) ∈ allGapComparisons m 1 :=
        mem_allGapComparisons.mpr ⟨a', c', hac, rfl⟩
      have h := hready _ (hH_fringe_sub _ (List.mem_cons_of_mem _ hmem))
      simp only [gapExpression, RateExpression.eval] at h
      linarith
    have hLge : Real.exp u ≤ P.referenceLog r₀ u := by
      rcases lt_or_eq_of_le (show r₀ ≤ last from Fin.le_def.mpr (by simp only [last]; omega))
        with hlt | heq
      · have := hgap1 r₀ last hlt
        rw [hLlast] at this
        linarith
      · rw [heq, hLlast]
    have hc0 := geom.constant_positive
    have hcM : geom.constant ≤ M := T.geometry_bound i
    have hΛ : Real.exp u / M ≤ P.rate r₀ u := by
      have h1 := (geom.real_rate_bounds sign r₀ r₀ u hz'.1).1
      refine le_trans ?_ h1
      calc Real.exp u / M ≤ P.referenceLog r₀ u / M :=
            div_le_div_of_nonneg_right hLge hM0.le
        _ ≤ P.referenceLog r₀ u / geom.constant :=
            div_le_div_of_nonneg_left (by linarith [Real.exp_pos u, hLge]) hc0 hcM
    have hεr₀ : geom.epsilon r₀ ≤ Emax := by
      refine ((T.test i).join_epsilon_guard r₀).trans ((le_max_right 0 _).trans ?_)
      exact Finset.single_le_sum (f := fun a' : Fin m => max 0 (W.maximumJoinEpsilon a'))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ r₀)
    have hε0 := geom.epsilon_positive r₀
    have heu : 0 < Real.exp u := Real.exp_pos u
    have h1 : geom.epsilon r₀ / P.rate r₀ u ≤ Emax * M / Real.exp u := by
      calc geom.epsilon r₀ / P.rate r₀ u ≤ geom.epsilon r₀ / (Real.exp u / M) :=
            div_le_div_of_nonneg_left hε0.le (div_pos heu hM0) hΛ
        _ ≤ Emax / (Real.exp u / M) := div_le_div_of_nonneg_right hεr₀ (div_pos heu hM0).le
        _ = Emax * M / Real.exp u := by field_simp
    have h2 : Real.pi / 2 + 3 / 2 * geom.constant ≤ K_phase := by rw [hK_phase]; linarith
    have h3 : K_phase * (Emax * M / Real.exp u) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ heu]
      have hg_le : g_fringe ≤ Real.exp u := (le_max_right _ _).trans he₀
      rw [hg_fringe, div_add_one hδ.ne', div_le_iff₀ hδ] at hg_le
      nlinarith
    have hcos_ratio :
        (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon r₀ / P.rate r₀ u) ≤ δ / 2 := by
      calc (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon r₀ / P.rate r₀ u)
          ≤ K_phase * (Emax * M / Real.exp u) :=
            mul_le_mul h2 h1 (div_nonneg hε0.le (lt_of_lt_of_le (div_pos heu hM0) hΛ).le) hK_phase0.le
        _ ≤ δ / 2 := h3
    have henter := geom.entering_boundary sign j hj_pos u hcs
    have hprev_eq : (⟨j.val - 1, by omega⟩ : Fin m) = r₀ := Fin.ext (by simp only; omega)
    rw [hprev_eq] at henter
    have hlow : (geom.room sign r₀).good u - (geom.room sign r₀).collarWidth u ≤
        signedHeight sign z := by
      have h_in : (geom.room sign j).lower u < signedHeight sign z := hz.2.1
      linarith
    have hcos_le : Real.cos (((geom.determination sign r₀).logarithm r₀ z).im) ≤ δ / 2 :=
      (owning_cos_le_from_lower_collar geom hz' hlow herr).trans hcos_ratio
    have hLpos := geom.reference_positive sign r₀ r₀ z.re hz'.1
    have hre_nonneg : 0 ≤ ((geom.determination sign r₀).scale r₀ z).re :=
      (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).le.trans
        (geom.retained_buffer sign r₀ r₀ z le_rfl hz')
    have hZ₀_eq :
        flagScales (stableChartExtension A) ((T.test i).input z) r₀ =
          (geom.determination sign r₀).scale r₀ z :=
      flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz'
        ((hrooms i).1 sign r₀ z hz') r₀
    have hscale_re :
        ((geom.determination sign r₀).scale r₀ z).re =
          ‖(geom.determination sign r₀).scale r₀ z‖ *
            Real.cos (((geom.determination sign r₀).logarithm r₀ z).im) := by
      simp only [BandDetermination.scale, Complex.exp_re, Complex.norm_exp]
    have hre_le :
        |((geom.determination sign r₀).scale r₀ z).re| ≤
          (δ / 2) * ‖flagScales (stableChartExtension A) ((T.test i).input z) r₀‖ := by
      rw [abs_of_nonneg hre_nonneg, hscale_re, ← hZ₀_eq]
      have := mul_le_mul_of_nonneg_left hcos_le
        (norm_nonneg (flagScales (stableChartExtension A) ((T.test i).input z) r₀))
      linarith
    have hlog_le :
        logPlusNorm ((geom.determination sign r₀).scale r₀ z) ≤
          (δ / 2) * ‖flagScales (stableChartExtension A) ((T.test i).input z) r₀‖ + K_fringe := by
      rw [← hZ₀_eq]
      exact logPlusNorm_le_mul_norm_add_const
        (flagScales (stableChartExtension A) ((T.test i).input z) r₀) (half_pos hδ)
    change |((geom.determination sign r₀).scale r₀ z).re| +
        logPlusNorm ((geom.determination sign r₀).scale r₀ z) ≤
      δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) r₀‖ + K
    linarith

/-- Current scales in rooms at or beyond the leading node have an eventual loss bound.
For later rooms use the leading comparison and angular bounds only on retained nodes.
The leading-room overlap uses the fringe quotient, including its small real part.
Source: `07-regular.tex:519–524`; `04-calculus.tex:455–489`. -/
theorem stable_scale_loss_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (sign' : Bool) (j' l : Fin m), (stableLeadNode A).val ≤ j'.val → j' ≤ l →
            z ∈ ((T.test i).geometry.room sign' j').domain →
              |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                  δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
  obtain ⟨K₀, H₀, hH₀, hbound⟩ :=
    stable_scale_loss_containing_eventually X C hC A word R' T seed E' hE hrooms δ hδ
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K H hK hH i sign j α hα hp hσ z hz hr sign' j' l _hlead hjl hz'
  exact hbound K H hK hH i sign j α hα hp hσ z hz hr sign' j' l hjl hz'

end Hilbert16.OneRateLayers
