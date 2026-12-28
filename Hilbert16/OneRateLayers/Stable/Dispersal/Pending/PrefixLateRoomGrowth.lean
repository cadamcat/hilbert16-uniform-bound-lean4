import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.PrefixLateRoomGrowth
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixJetIdentity
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixLate
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Raw growth of the late prefix labels of a stable jet on whole bands

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

set_option maxHeartbeats 800000

/-- The ball data furnished by the late prefix estimate, packaged as a four-tuple
`(C₀, ε₀, M, c)` with the properties needed for the Cauchy estimate. -/
private theorem exists_lateBallConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    ∃ p : ℝ × ℝ × ℝ × ℝ, 1 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
          (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
          (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
          AnalyticOnNhd ℂ (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
            (Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1))) ∧
          ∀ x ∈ Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1)),
            ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤
              p.2.2.1 * Real.exp (p.2.2.2 * s) := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ := stablePrefixLate_ball X C word A j α hl hσ
  exact ⟨(C₀, ε₀, M, c), hC₀, hε₀, hM, hc, hball⟩

/-- The selected ball constants of a label, with harmless defaults off the
late-prefix range. -/
private noncomputable def lateBallConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val) : ℝ × ℝ × ℝ × ℝ := by
  classical
  exact if h : (stableLeadNode A).val < j.val ∧ stableInverseIndex A < j.val then
    Classical.choose (exists_lateBallConstants X C word A j α h.1 h.2)
  else (1, 1, 0, 0)

/-- The properties of the selected ball constants on the late-prefix range. -/
private theorem lateBallConstants_spec (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    1 ≤ (lateBallConstants X C word A j α).1 ∧
    0 < (lateBallConstants X C word A j α).2.1 ∧
    0 ≤ (lateBallConstants X C word A j α).2.2.1 ∧
    0 ≤ (lateBallConstants X C word A j α).2.2.2 ∧
    ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
          (Metric.ball x₀ ((lateBallConstants X C word A j α).2.1 *
            Real.exp (-((lateBallConstants X C word A j α).2.2.2 * s)) /
            ((lateBallConstants X C word A j α).1 * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ ((lateBallConstants X C word A j α).2.1 *
            Real.exp (-((lateBallConstants X C word A j α).2.2.2 * s)) /
            ((lateBallConstants X C word A j α).1 * W) ^ (m + 1)),
          ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤
            (lateBallConstants X C word A j α).2.2.1 *
              Real.exp ((lateBallConstants X C word A j α).2.2.2 * s) := by
  unfold lateBallConstants
  rw [dif_pos (show (stableLeadNode A).val < j.val ∧ stableInverseIndex A < j.val from ⟨hl, hσ⟩)]
  exact Classical.choose_spec (exists_lateBallConstants X C word A j α hl hσ)

/-- The selected ball constants of a raw packet label, read through its band
and prefix. -/
private noncomputable def lateLabelConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (l : Bool × PacketLabel m) : ℝ × ℝ × ℝ × ℝ := by
  classical
  exact match l.2 with
  | ⟨j', α⟩ =>
    if h : j'.val < m then lateBallConstants X C word A ⟨j'.val, h⟩ α else (1, 1, 0, 0)

/-- The default and selected ball constants are nonnegative where needed. -/
private theorem lateLabelConstants_bounds (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (l : Bool × PacketLabel m) :
    1 ≤ (lateLabelConstants X C word A l).1 ∧
    0 < (lateLabelConstants X C word A l).2.1 ∧
    0 ≤ (lateLabelConstants X C word A l).2.2.1 ∧
    0 ≤ (lateLabelConstants X C word A l).2.2.2 := by
  classical
  rcases l with ⟨sign, j', α⟩
  dsimp only [lateLabelConstants]
  split_ifs with h
  · dsimp only [lateBallConstants]
    split_ifs with h2
    · obtain ⟨h1, h2', h3, h4, -⟩ := Classical.choose_spec
        (exists_lateBallConstants X C word A ⟨j'.val, h⟩ α h2.1 h2.2)
      exact ⟨h1, h2', h3, h4⟩
    · norm_num
  · norm_num

/-- A norm bound by an exponential gives the same bound for `log⁺`. -/
private theorem logPlusNorm_le_of_norm_le_exp {x : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ≤ Real.exp t) : logPlusNorm x ≤ t := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le (by simpa using Real.one_le_exp ht) h

/-- After the first index of the inverse leading clock the raw jets of a re-evaluated stable jet grow on whole bands below their sides at one constant and threshold of the family: Cauchy estimates on complex balls of radius `exp (-C (Re Z_j + L_j))` about the test input, on which the prefix function is holomorphic and bounded by `exp (C Re Z_j)` (`stablePrefixLate_ball`), cost `exp (C (Re Z_j + L_j))`, absorbed by the inward buffer of the band. Source: `07-regular.tex:459–509,528–557`. -/
theorem stable_prefixLateRoomGrowth_of_ball (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      stableLabelPrefix X C A word sign j α ∧ stableInverseIndex A < j.val := by
  classical
  unfold RawRoomGrowthOn
  let Rw : PacketRequest m n k b := (stableRequestPlan X C hC A word R').working
  by_cases hne : (requestedMainLabels Rw).Nonempty
  · let Cfun : Bool × PacketLabel m → ℝ := fun l => (lateLabelConstants X C word A l).1
    let Efun : Bool × PacketLabel m → ℝ := fun l => (lateLabelConstants X C word A l).2.1
    let Mfun : Bool × PacketLabel m → ℝ := fun l => (lateLabelConstants X C word A l).2.2.1
    let cfun : Bool × PacketLabel m → ℝ := fun l => (lateLabelConstants X C word A l).2.2.2
    let Cbar : ℝ := (requestedMainLabels Rw).sup' hne Cfun
    let εinf : ℝ := (requestedMainLabels Rw).inf' hne Efun
    let εbar : ℝ := min εinf 1
    let Mbar : ℝ := (requestedMainLabels Rw).sup' hne Mfun
    let cbar : ℝ := (requestedMainLabels Rw).sup' hne cfun
    have hεbar_pos : 0 < εbar := by
      have hinf : 0 < εinf := by
        dsimp only [εinf]
        rw [Finset.lt_inf'_iff]
        intro l _
        exact (lateLabelConstants_bounds X C word A l).2.1
      dsimp only [εbar]
      exact lt_min hinf one_pos
    have hεbar_one : εbar ≤ 1 := by
      dsimp only [εbar]
      exact min_le_right _ _
    have hCbar_one : 1 ≤ Cbar := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 1 ≤ Cfun l := (lateLabelConstants_bounds X C word A l).1
      have h2 : Cfun l ≤ Cbar :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := Cfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    have hCbar_pos : 0 < Cbar := lt_of_lt_of_le one_pos hCbar_one
    have hMbar_nonneg : 0 ≤ Mbar := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 0 ≤ Mfun l := (lateLabelConstants_bounds X C word A l).2.2.1
      have h2 : Mfun l ≤ Mbar :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := Mfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    have hcbar_nonneg : 0 ≤ cbar := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 0 ≤ cfun l := (lateLabelConstants_bounds X C word A l).2.2.2
      have h2 : cfun l ≤ cbar :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := cfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u : ℝ, U ≤ u → T.geometry_error.value u ≤ 1 :=
      Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds zero_lt_one))
    have hm : 0 < m := stableMap_nodes_pos A
    let last : Fin m := ⟨m - 1, by omega⟩
    let nmax : ℕ := Rw.derivatives.sup List.length
    let M₁ : ℝ := max 1 Mbar
    let Aa : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
      (nmax : ℝ) * (-Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1))
    let cc : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
    obtain ⟨T₀, K', hT₀_one, hK'_nonneg, habsorb⟩ :=
      exists_log_absorb Aa cc T.commonBound T.commonBound_positive
    let K₀ : ℝ := (1 + (nmax : ℝ)) * cbar + K'
    let H₀ : RateThreshold m := ⟨List.ofFn (fun j : Fin m =>
        (RateExpression.logarithm j, T₀)) ++
      ((RateExpression.logarithm last, Real.exp U) :: allGapComparisons m 0)⟩
    have hK₀_nonneg : 0 ≤ K₀ := by
      have h1 : (0 : ℝ) ≤ (1 + (nmax : ℝ)) * cbar := by
        apply mul_nonneg (by positivity) hcbar_nonneg
      dsimp only [K₀]
      linarith
    have hH₀_covers : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
      intro e he
      simp only [H₀, List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | he
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨a, bb, hab, rfl⟩ := mem_allGapComparisons.mp he
        obtain ⟨t, ht, hte⟩ := T.gap_comparisons a bb hab
        exact ⟨t, ht, hte.symm⟩
    refine ⟨K₀, H₀, hK₀_nonneg, hH₀_covers, ?_⟩
    intro i sign j α hl hP w hw z hz admitted hready
    have listed : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ requestedMainLabels Rw :=
      mem_requestedMainLabels.mpr hl
    -- abbreviations for the pointwise argument
    let T' : PacketTest F n b Rw := T.test i
    let u : ℝ := z.re
    let L : ℝ := T'.path.referenceLog j u
    let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
    let x₀ : ComplexSpace (n + k) := T'.input z
    let W : ℝ := Real.exp (L + 1)
    have hzD : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
    have hzSide : signedHeight sign z ≤ (T'.geometry.room sign j).side z.re := hz.2
    have hlead : (stableLeadNode A).val < j.val := hP.1.2.2
    have hσ : stableInverseIndex A < j.val := hP.2
    -- readiness consequences
    have hL_T0 : T₀ ≤ L := by
      have hmem : (RateExpression.logarithm j, T₀) ∈
          List.ofFn (fun j' : Fin m => (RateExpression.logarithm j', T₀)) :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      have h := hready (RateExpression.logarithm j, T₀) (by simp [H₀, hmem])
      change T₀ ≤ T'.path.referenceLog j z.re at h
      exact h
    have hstart : T'.path.start < u := by
      have h1 := hzD.1
      rw [T'.geometry.common_start] at h1
      exact lt_of_le_of_lt T'.geometry.path_start h1
    have hlast : T'.path.smallestNode = last := by
      apply Fin.ext
      have h := T'.path.smallest_last
      simp only [last]
      omega
    have hUu : U ≤ u := by
      have hmem : (RateExpression.logarithm last, Real.exp U) ∈
          ((RateExpression.logarithm last, Real.exp U) :: allGapComparisons m 0) :=
        List.mem_cons_self
      have h := hready (RateExpression.logarithm last, Real.exp U) (by simp [H₀, hmem])
      change Real.exp U ≤ T'.path.referenceLog last u at h
      rw [← hlast, T'.path.smallest_log u hstart, Real.exp_le_exp] at h
      exact h
    have herr1 : T'.geometry.error.value u ≤ 1 :=
      (T.geometry_error_bound i u ((T.test i).cut_le_re_of_mem_room hzD)).trans (hU u hUu)
    have hLpos : 1 < L := T'.geometry.reference_positive sign j j u hzD.1
    have hL_nonneg : 0 ≤ L := by linarith
    have hgap : ∀ l : Fin m, j < l → T'.path.referenceLog l u ≤ L := by
      intro l hjl
      have hmem : (gapExpression j l, (0 : ℝ)) ∈ allGapComparisons m 0 :=
        mem_allGapComparisons.mpr ⟨j, l, hjl, rfl⟩
      have h := hready (gapExpression j l, 0) (by simp [H₀, hmem])
      change 0 ≤ T'.path.referenceLog j u + -1 * T'.path.referenceLog l u at h
      linarith
    -- the scales at the test input are the band scales
    have hscale_eq : ∀ l, flagScales (stableChartExtension A) x₀ l =
        (T'.geometry.determination sign j).scale l z := by
      intro l
      exact flagScales_input_eq_scale (stableChartExtension A) T' hzD
        (fun l' => chartBackground_of_evaluation (stableJet X C hC A word)
          (stableMap_nodes_pos A) (E' i) sign j z hzD l') l
    -- positivity and the real part of the own scale
    have hre_pos : ∀ l : Fin m, j ≤ l →
        0 < ((T'.geometry.determination sign j).scale l z).re := by
      intro l hjl
      have hbuf := T'.geometry.retained_buffer sign j l z hjl hzD
      have hpos : 0 < T'.path.scale l u /
          (1 + T'.path.referenceLog l u) ^ T'.geometry.bufferPower := by
        apply div_pos
        · simp only [FreePath.scale]
          exact Real.exp_pos _
        · exact pow_pos (by linarith [T'.geometry.reference_positive sign j l u hzD.1]) _
      exact lt_of_lt_of_le hpos hbuf
    have hs_pos : 0 < s := by
      dsimp only [s]
      exact hre_pos j le_rfl
    have hs_nonneg : 0 ≤ s := hs_pos.le
    have hW_one : 1 ≤ W := by
      dsimp only [W]
      exact Real.one_le_exp (by linarith)
    have hW_pos : 0 < W := lt_of_lt_of_le one_pos hW_one
    -- norm bounds on the scales from the own node on
    have hWx : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W := by
      intro l hjl
      rw [hscale_eq l]
      have hLl : T'.path.referenceLog l u ≤ L := by
        by_cases hlj : l = j
        · subst hlj
          exact le_rfl
        · exact hgap l (lt_of_le_of_ne hjl (Ne.symm hlj))
      have hlog := T'.geometry.angular_real sign j l z hjl hzD
      have hre : ((T'.geometry.determination sign j).logarithm l z).re ≤ L + 1 := by
        have h1 : ((T'.geometry.determination sign j).logarithm l z).re ≤
            T'.path.referenceLog l u + T'.geometry.error.value u := by
          linarith [(abs_le.mp hlog).2]
        linarith
      have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ =
          Real.exp (((T'.geometry.determination sign j).logarithm l z).re) := by
        rw [BandDetermination.scale]
        exact Complex.norm_exp _
      rw [hnorm]
      exact Real.exp_le_exp.mpr hre
    -- the real parts of the scales from the own node on
    have hsx : ∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
      intro l hjl
      rw [hscale_eq l]
      by_cases hlj : l = j
      · subst hlj
        dsimp only [s]
        rw [abs_of_pos hs_pos]
      · have hlt : j < l := lt_of_le_of_ne hjl (Ne.symm hlj)
        have hpos : 0 < ((T'.geometry.determination sign j).scale l z).re :=
          hre_pos l (le_of_lt hlt)
        rw [abs_of_pos hpos]
        have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re := by
          apply Finset.sum_nonneg
          intro i hi
          rw [Finset.mem_filter] at hi
          exact (hre_pos i (le_of_lt hi.2)).le
        have hsingle : ((T'.geometry.determination sign j).scale l z).re ≤
            ∑ i ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale i z).re := by
          exact Finset.single_le_sum
            (f := fun i : Fin m => ((T'.geometry.determination sign j).scale i z).re)
            (s := Finset.univ.filter (j < ·)) (a := l)
            (fun i hi => by
              rw [Finset.mem_filter] at hi
              exact (hre_pos i (le_of_lt hi.2)).le)
            (by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hlt⟩)
        have hin := T'.geometry.inward_buffer sign j z hzD hzSide
        simp only [FreePath.scale] at hin
        have hterm : 0 < Real.exp (T'.path.referenceLog j u) /
            (T'.geometry.constant *
              Real.rpow (T'.path.referenceLog j u) (T'.geometry.sidePower + 1)) := by
          apply div_pos (Real.exp_pos _)
          exact mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [T'.geometry.reference_positive sign j j u hzD.1]) _)
        have hsw : T'.geometry.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) ≤ s := by
          dsimp only [s]
          linarith
        have hsum_le : (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) ≤ s := by
          have hsw1 : 1 ≤ T'.geometry.sideWeight :=
            le_trans (by norm_num) T'.geometry.sideWeight_large
          nlinarith
        exact hsingle.trans hsum_le
    -- the inward buffer in the form used by the log absorption
    have hbufG : Real.exp L /
        (T.commonBound * Real.rpow L (T'.geometry.sidePower + 1)) ≤ s := by
      have hin := T'.geometry.inward_buffer sign j z hzD hzSide
      simp only [FreePath.scale] at hin
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale i z).re := by
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_filter] at hi
        exact (hre_pos i (le_of_lt hi.2)).le
      have hconst_le : T'.geometry.constant ≤ T.commonBound := T.geometry_bound i
      have hrpow_nonneg : 0 ≤ Real.rpow L (T'.geometry.sidePower + 1) :=
        Real.rpow_nonneg hL_nonneg _
      have hterm_le : Real.exp L /
            (T.commonBound * Real.rpow L (T'.geometry.sidePower + 1)) ≤
          Real.exp L /
            (T'.geometry.constant * Real.rpow L (T'.geometry.sidePower + 1)) := by
        apply div_le_div_of_nonneg_left (Real.exp_pos L).le
        · exact mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith) _)
        · exact mul_le_mul_of_nonneg_right hconst_le hrpow_nonneg
      have hle1 : Real.exp L /
          (T'.geometry.constant * Real.rpow L (T'.geometry.sidePower + 1)) ≤ s := by
        have hside_nonneg : 0 ≤ T'.geometry.sideWeight := T'.geometry.sideWeight_positive.le
        have hprod_nonneg : 0 ≤ T'.geometry.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) :=
          mul_nonneg hside_nonneg hsum_nonneg
        dsimp only [s]
        linarith
      exact hterm_le.trans hle1
    -- the jet identity and the selected ball constants
    have hseedmem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
      by rwa [← (hE i).domain]
    have hjetE : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        ((seed i).raw sign ⟨j.castSucc, α⟩).jet w z :=
      (hE i).raw_jet sign ⟨j.castSucc, α⟩ w z hseedmem
    obtain ⟨hx₀dom, hjetseed⟩ :=
      stablePrefix_jet_eq X C hC A word (seed i) hP.1 hseedmem
    have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w
          (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀ := by
      rw [hjetE, hjetseed w]
    have hlab : lateLabelConstants X C word A (sign, ⟨j.castSucc, α⟩) =
        lateBallConstants X C word A j α := by
      simp only [lateLabelConstants, Fin.val_castSucc]
      rw [dif_pos j.isLt]
    have hspec := lateBallConstants_spec X C word A j α hlead hσ
    obtain ⟨hpC1, hpE0, hpM0, hpc0, hpball⟩ := hspec
    have hpC_le : (lateBallConstants X C word A j α).1 ≤ Cbar := by
      have h2 : Cfun (sign, ⟨j.castSucc, α⟩) ≤ Cbar :=
        (Finset.le_sup'_iff (H := hne) (f := Cfun)).2 ⟨_, listed, le_rfl⟩
      have h1 : Cfun (sign, ⟨j.castSucc, α⟩) =
          (lateBallConstants X C word A j α).1 := by
        simp [Cfun, hlab]
      rwa [h1] at h2
    have hpE_le : εinf ≤ (lateBallConstants X C word A j α).2.1 := by
      have h2 : Efun (sign, ⟨j.castSucc, α⟩) ≤ (lateBallConstants X C word A j α).2.1 := by
        simp [Efun, hlab]
      have h1 : εinf ≤ Efun (sign, ⟨j.castSucc, α⟩) :=
        (Finset.inf'_le_iff (H := hne) (f := Efun)).2 ⟨_, listed, le_rfl⟩
      exact h1.trans h2
    have hεbar_le : εbar ≤ (lateBallConstants X C word A j α).2.1 :=
      (min_le_left _ _).trans hpE_le
    have hpM_le : (lateBallConstants X C word A j α).2.2.1 ≤ Mbar := by
      have h2 : Mfun (sign, ⟨j.castSucc, α⟩) ≤ Mbar :=
        (Finset.le_sup'_iff (H := hne) (f := Mfun)).2 ⟨_, listed, le_rfl⟩
      have h1 : Mfun (sign, ⟨j.castSucc, α⟩) =
          (lateBallConstants X C word A j α).2.2.1 := by
        simp [Mfun, hlab]
      rwa [h1] at h2
    have hpc_le : (lateBallConstants X C word A j α).2.2.2 ≤ cbar := by
      have h2 : cfun (sign, ⟨j.castSucc, α⟩) ≤ cbar :=
        (Finset.le_sup'_iff (H := hne) (f := cfun)).2 ⟨_, listed, le_rfl⟩
      have h1 : cfun (sign, ⟨j.castSucc, α⟩) =
          (lateBallConstants X C word A j α).2.2.2 := by
        simp [cfun, hlab]
      rwa [h1] at h2
    -- the ball on which analyticity and boundedness hold
    let r : ℝ := εbar * Real.exp (-(cbar * s)) / (Cbar * W) ^ (m + 1)
    have hr_pos : 0 < r := by
      dsimp only [r]
      have hden : 0 < (Cbar * W) ^ (m + 1) :=
        pow_pos (mul_pos hCbar_pos hW_pos) _
      exact div_pos (mul_pos hεbar_pos (Real.exp_pos _)) hden
    have hr_le : r ≤ (lateBallConstants X C word A j α).2.1 *
        Real.exp (-((lateBallConstants X C word A j α).2.2.2 * s)) /
        ((lateBallConstants X C word A j α).1 * W) ^ (m + 1) := by
      dsimp only [r]
      apply div_le_div₀
      · exact mul_nonneg hpE0.le (Real.exp_pos _).le
      · exact mul_le_mul hεbar_le
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hpE0.le
      · exact pow_pos (mul_pos (by linarith [hpC1]) hW_pos) _
      · apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right hpC_le hW_pos.le
    have hball_at := hpball W s hW_one hs_nonneg x₀ hx₀dom hWx hsx
    have hana_lab := hball_at.1
    have hbnd_lab := hball_at.2
    have hana : AnalyticOnNhd ℂ
        (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
        (Metric.ball x₀ r) :=
      fun x hx => hana_lab x (Metric.ball_subset_ball hr_le hx)
    have hbnd : ∀ x ∈ Metric.ball x₀ r,
        ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤
          Mbar * Real.exp (cbar * s) := by
      intro x hx
      have h1 := hbnd_lab x (Metric.ball_subset_ball hr_le hx)
      have hexp : Real.exp ((lateBallConstants X C word A j α).2.2.2 * s) ≤
          Real.exp (cbar * s) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖
          ≤ (lateBallConstants X C word A j α).2.2.1 *
              Real.exp ((lateBallConstants X C word A j α).2.2.2 * s) := h1
        _ ≤ Mbar * Real.exp (cbar * s) :=
            mul_le_mul hpM_le hexp (Real.exp_pos _).le hMbar_nonneg
    -- Cauchy estimates with one radius share per derivative order
    let δ : ℝ := r / ((w.length : ℝ) + 1)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact div_pos hr_pos (by positivity)
    have hcenter : x₀ ∈ Metric.ball x₀ (r - (w.length : ℝ) * δ) := by
      rw [Metric.mem_ball, dist_self]
      have hNpos : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
      have hfrac : (w.length : ℝ) / ((w.length : ℝ) + 1) < 1 := by
        rw [div_lt_one hNpos]
        linarith
      have hmul : (w.length : ℝ) * δ =
          r * ((w.length : ℝ) / ((w.length : ℝ) + 1)) := by
        dsimp only [δ]
        field_simp
      rw [hmul]
      nlinarith
    have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
      (f := stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
      (x := x₀) (R := r) (M := Mbar * Real.exp (cbar * s))
      hana hbnd w (δ := δ) hδ_pos (y := x₀) hcenter
    -- the Cauchy loss converted to a logarithm
    have hNw_le : (w.length : ℝ) ≤ (nmax : ℝ) := by
      have h := Finset.le_sup (s := Rw.derivatives) (f := List.length) hw
      dsimp only [nmax]
      exact_mod_cast h
    have hδ_eq : δ = r / ((w.length : ℝ) + 1) := rfl
    have hlog_r : Real.log r = Real.log εbar - cbar * s -
        ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) := by
      dsimp only [r]
      have h1 : εbar * Real.exp (-(cbar * s)) ≠ 0 :=
        (mul_pos hεbar_pos (Real.exp_pos _)).ne'
      have h2 : (Cbar * W) ^ (m + 1) ≠ 0 :=
        (pow_pos (mul_pos hCbar_pos hW_pos) _).ne'
      rw [Real.log_div h1 h2, Real.log_mul hεbar_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow]
      have h3 : Real.log (Cbar * W) = Real.log Cbar + (L + 1) := by
        rw [Real.log_mul hCbar_pos.ne' hW_pos.ne']
        dsimp only [W]
        rw [Real.log_exp]
      rw [h3]
      push_cast
      ring
    have hlog_δ : Real.log δ = Real.log r - Real.log ((w.length : ℝ) + 1) := by
      dsimp only [δ]
      exact Real.log_div hr_pos.ne' (by positivity)
    -- bound the log of the Cauchy right-hand side
    have hN_nonneg : (0 : ℝ) ≤ (w.length : ℝ) := by positivity
    have hlogN_nonneg : 0 ≤ Real.log ((w.length : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hlogε_nonpos : Real.log εbar ≤ 0 := Real.log_nonpos hεbar_pos.le hεbar_one
    have hlogC_nonneg : 0 ≤ Real.log Cbar := Real.log_nonneg hCbar_one
    have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hcs_nonneg : 0 ≤ cbar * s := mul_nonneg hcbar_nonneg hs_nonneg
    have hrest_nonneg : 0 ≤ -Real.log εbar + cbar * s +
        ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) := by
      have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) :=
        mul_nonneg hm1_nonneg (by linarith)
      linarith
    have hB_nonneg : 0 ≤ Real.log ((w.length : ℝ) + 1) - Real.log εbar +
        cbar * s + ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) := by
      linarith
    have hlogN_le : Real.log ((w.length : ℝ) + 1) ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      linarith
    have hkey : (w.length : ℝ) *
        (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
          ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) ≤
        (nmax : ℝ) *
        (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
          ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by
      have h1 : (w.length : ℝ) * Real.log ((w.length : ℝ) + 1) ≤
          (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
        mul_le_mul hNw_le hlogN_le (by positivity) (by positivity)
      have h2 : (w.length : ℝ) * (-Real.log εbar + cbar * s +
          ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) ≤
          (nmax : ℝ) * (-Real.log εbar + cbar * s +
            ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) :=
        mul_le_mul_of_nonneg_right hNw_le hrest_nonneg
      have hwsplit : (w.length : ℝ) *
          (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
            ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) =
          (w.length : ℝ) * Real.log ((w.length : ℝ) + 1) +
            (w.length : ℝ) * (-Real.log εbar + cbar * s +
              ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by ring
      have hnsplit : (nmax : ℝ) *
          (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
            ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) =
          (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
            (nmax : ℝ) * (-Real.log εbar + cbar * s +
              ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by ring
      rw [hwsplit, hnsplit]
      linarith
    have hlog_cauchy : Real.log ((M₁ * Real.exp (cbar * s)) / δ ^ w.length) ≤
        Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
      have hM1pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hδpowpos : 0 < δ ^ w.length := pow_pos hδ_pos _
      have hnum_pos : 0 < M₁ * Real.exp (cbar * s) := mul_pos hM1pos (Real.exp_pos _)
      have hmain : Real.log ((M₁ * Real.exp (cbar * s)) / δ ^ w.length) =
          Real.log M₁ + cbar * s +
            (w.length : ℝ) *
              (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
                ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by
        rw [Real.log_div hnum_pos.ne' hδpowpos.ne', Real.log_mul hM1pos.ne'
          (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, hlog_δ, hlog_r]
        ring
      have hright : Real.log M₁ + cbar * s +
            (nmax : ℝ) *
              (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
                ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) =
          Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
        dsimp only [Aa, cc]
        ring
      rw [hmain]
      calc Real.log M₁ + cbar * s +
            (w.length : ℝ) *
              (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
                ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)))
          ≤ Real.log M₁ + cbar * s +
              (nmax : ℝ) *
                (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
                  ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by
            linarith [hkey]
        _ = Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := hright
    -- passage from the exponential bound to `log⁺`
    have hexp_bound : ‖complexIndependentJet w
        (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀‖ ≤
        Real.exp (Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L)) := by
      have hMle : Mbar * Real.exp (cbar * s) ≤ M₁ * Real.exp (cbar * s) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      refine hcauchy.trans ?_
      have hδpowpos : 0 < δ ^ w.length := pow_pos hδ_pos _
      have hrhs_pos : 0 < (M₁ * Real.exp (cbar * s)) / δ ^ w.length :=
        div_pos (mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
          (Real.exp_pos _)) hδpowpos
      calc (Mbar * Real.exp (cbar * s)) / δ ^ w.length
          ≤ (M₁ * Real.exp (cbar * s)) / δ ^ w.length :=
            div_le_div_of_nonneg_right hMle hδpowpos.le
        _ = Real.exp (Real.log ((M₁ * Real.exp (cbar * s)) / δ ^ w.length)) :=
            (Real.exp_log hrhs_pos).symm
        _ ≤ Real.exp (Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L)) :=
            Real.exp_le_exp.mpr hlog_cauchy
    -- nonnegativity of the exponent
    have ht_nonneg : 0 ≤ Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
      have hnm : (0 : ℝ) ≤ (nmax : ℝ) := by positivity
      have hlogM₁ : 0 ≤ Real.log M₁ := Real.log_nonneg (le_max_left _ _)
      have hlognmax : 0 ≤ Real.log ((nmax : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hlogε : Real.log εbar ≤ 0 := Real.log_nonpos hεbar_pos.le hεbar_one
      have hlogC : 0 ≤ Real.log Cbar := Real.log_nonneg hCbar_one
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hcs : 0 ≤ cbar * s := mul_nonneg hcbar_nonneg hs_nonneg
      have hinner : 0 ≤ -Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1) := by
        have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log Cbar + 1) :=
          mul_nonneg hm1 (by linarith)
        linarith
      have hterm1 : 0 ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
        mul_nonneg hnm hlognmax
      have hterm2 : 0 ≤ (nmax : ℝ) *
          (-Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1)) :=
        mul_nonneg hnm hinner
      have hterm3 : 0 ≤ (nmax : ℝ) * ((m : ℝ) + 1) * L :=
        mul_nonneg (mul_nonneg hnm hm1) hL_nonneg
      have hterm4 : 0 ≤ (nmax : ℝ) * (cbar * s) := mul_nonneg hnm hcs
      have hexp : Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) =
          Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
            (nmax : ℝ) * (-Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1)) +
            cbar * s + (nmax : ℝ) * (cbar * s) +
            (nmax : ℝ) * ((m : ℝ) + 1) * L := by
        dsimp only [Aa, cc]
        ring
      rw [hexp]
      linarith
    have hlogPlus : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
        Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
      rw [hjet]
      exact logPlusNorm_le_of_norm_le_exp ht_nonneg hexp_bound
    -- the inward buffer absorbs the affine logarithm
    have habs := habsorb L s T'.geometry.sidePower hL_T0 T'.geometry.sidePower_upper hbufG
    have hK₀_final : (cbar + (nmax : ℝ) * cbar) * s + K' * s = K₀ * s := by
      dsimp only [K₀]
      ring
    calc logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z)
        ≤ Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := hlogPlus
      _ = (cbar + (nmax : ℝ) * cbar) * s + (Aa + cc * L) := by ring
      _ ≤ (cbar + (nmax : ℝ) * cbar) * s + K' * s := by linarith
      _ = K₀ * s := hK₀_final
  · have hempty : (requestedMainLabels Rw) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, ⟨[]⟩, le_rfl, ?_, ?_⟩
    · intro e he
      exact absurd he (by simp)
    · intro i sign j α hl hP w hw z hz admitted hready
      have listed : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ requestedMainLabels Rw :=
        mem_requestedMainLabels.mpr hl
      rw [hempty] at listed
      exact absurd listed (Finset.notMem_empty _)

end Hilbert16.OneRateLayers
