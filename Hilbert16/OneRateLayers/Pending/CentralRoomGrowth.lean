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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.CentralAnalyticOuter
import Hilbert16.OneRateLayers.Pending.CentralJetIdentity
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerPointMotion
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.PassageJetBound
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Raw growth of the central labels of a layer jet on whole bands
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Constants. `nmax := R.derivatives.sup List.length` for `R := (layerRequestPlan X C hC A word R').working`; `M` from `Φ.exists_jet_bound C word`, `M₁ := max 1 M`; `δb := min B.amplitude (min B.inputRadius B.parameterRadius) / 2 > 0`; `C₀` from `layerPoint_motion A δb`; `G := T.commonBound`; `Aa := Real.log M₁ + nmax * Real.log (nmax + 1) + nmax * (m + 1) * (Real.log C₀ + 1)`, `cc := nmax * (m + 1)`; `T₀, K₀` from `exists_log_absorb Aa cc G T.commonBound_positive`; `U` with `T.geometry_error.value u ≤ 1` for `u ≥ U` (`T.geometry_error.tends_zero`). Threshold `H₀ := (List.ofFn fun j => (.logarithm j, T₀)) ++ (.logarithm ⟨m-1,_⟩, Real.exp U) :: allGapComparisons m 0` (`Pending/GapComparisons.lean`); its expressions are family comparisons (`T.logarithm_comparisons`, `T.gap_comparisons`). At a requested central label, `z ∈ belowSide` of room `j`, ready, `u := z.re`, `T' := T.test i`, `x₀ := T'.input z`: (1) `layerCentral_jet_eq … (hE i) hc hz.1` gives `x₀ ∈ layerCentralDomain Φ (layerChartData A)` and the jet as `complexIndependentJet word' f x₀`, `f x := layerComplexJet Φ C word ((layerChartData A).point x)`; `(layerChartData A).point = (layerBaseChartData A).point` (`layerChartData_point`). `j ≤ layerLeadNode A` from `hc` (`j.val = 0` or the second clause). (2) Plan room: `fitPlanRoom_inside _ _ (isOpen_layerPlanRoom …) (germ_mem_layerPlanRoom …) ((T'.room_ordinary_range hz.1).2)` puts `T'.ordinary.value z = complexOrdinaryPart x₀` (`PacketTest.input`, `Fin.append_left`) in `layerBoxRoom B (layerChartData A)`: bounded point in the `1×` box, and (`LayerChartData.restrict_ordinaryDomain`) in `ball (complexify b) (layerChartRadius A)`. (3) Scales: `chartBackground_of_evaluation (layerJet …) (layerMap_nodes_pos A) (E' i)` and `flagScales_input_eq_scale` give `flagScales (layerChartExtension A) x₀ l = (T'.geometry.determination sign j).scale l z` (and `flagScales (layerBaseExtension D) = flagScales (layerChartExtension A)`, `rfl`). For `j ≤ l`: `‖scale l z‖ = Real.exp (Re logarithm l z) ≤ Real.exp (L_l u + error u)` (`Complex.norm_exp`, `T'.geometry.angular_real`), `error u ≤ T.geometry_error u ≤ 1` (readiness of `(logarithm last, exp U)`, `T'.path.smallest_log`, `smallest_last`, start ordering as in `ChartRoomGeometry.lean` `facts`), `L_l u ≤ L_j u` (gap readiness), so all are `≤ W := Real.exp (L_j u + 1)`. (4) For `x ∈ ball x₀ r`, `r := 1 / (C₀ W)^(m+1)`: `layerPoint_motion` gives the ordinary part in `(layerBaseChartData A).ordinaryDomain`, the clock within `1/2` of `q₀ := point₁ x₀`, which lies in `clockSector Φ.sectorThreshold Φ.sectorSlope` (from (1)), and the bounded point within `δb` of `point₂ x₀`, hence in the `3/2` box. So `Φ.sector_margin q₀` puts `point x` in `clockSector Φ.outerThreshold Φ.outerSlope ×ˢ` the `2×` box; `analyticAt_layerCentral_outer` gives analyticity, `exists_jet_bound` gives `‖f x‖ ≤ M₁`. (5) `complexIndependentJet_bound_of_ball` (`Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`) with `δ := r / (Nw + 1)`, `Nw := word'.length ≤ nmax` (`Finset.le_sup`), at `y = x₀`: `‖jet‖ ≤ M₁ * ((Nw + 1) / r)^Nw`. Then `logPlusNorm jet ≤ Real.log M₁ + Nw * Real.log (Nw + 1) + Nw * (m + 1) * (Real.log C₀ + L_j u + 1) ≤ Aa + cc * L_j u` (`Real.log_le_log`, `Real.log_mul`, `Real.log_pow`, `Real.log_exp`; if the norm is `≤ 1` the left side is `0`). (6) `T'.geometry.inward_buffer sign j z hz.1 hz.2`: the sum term is `≥ 0` (`retained_buffer`, positivity), `T'.geometry.constant ≤ G` (`T.geometry_bound`), so `Real.exp (L_j u) / (G * Real.rpow (L_j u) (sidePower + 1)) ≤ Re scale j z` (`FreePath.scale`); `sidePower ≤ 4` (`sidePower_upper`), `L_j u ≥ T₀` (readiness); conclude with `exists_log_absorb`. -/
/-- Up to the leading node the raw jets of a re-evaluated layer jet grow on whole bands below their sides at one constant and threshold of the family: Cauchy estimates on complex balls of radius `exp (-C L_j)` about the test input, on which the clock stays within `1/2` of the passage sector and the passage is bounded, cost `exp (C L_j)`, absorbed by the inward buffer of the band. Source: `07-regular.tex:528–557`. -/
theorem layer_centralRoomGrowth (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' (layerLabelCentral X C A word) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, ⟨[]⟩, le_refl _, by simp, fun i sgn j α _ => Fin.elim0 j⟩
  -- The constants of the estimate.
  obtain ⟨M, hM⟩ := Φ.exists_jet_bound C word
  set M₁ : ℝ := max 1 M with hM₁def
  have hM₁1 : 1 ≤ M₁ := le_max_left _ _
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁1
  set δb : ℝ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2 with hδbdef
  have hδbpos : 0 < δb :=
    div_pos (lt_min B.amplitude_positive (lt_min B.input_positive B.parameter_positive)) two_pos
  have hδb1 : δb ≤ B.amplitude / 2 := by
    rw [hδbdef]
    have h1 : min B.amplitude (min B.inputRadius B.parameterRadius) ≤ B.amplitude :=
      min_le_left _ _
    exact (div_le_div_iff₀ (b := (2 : ℝ)) (d := (2 : ℝ)) (by norm_num) (by norm_num)).mpr
      (by linarith)
  have hδb2 : δb ≤ B.inputRadius / 2 := by
    rw [hδbdef]
    have h1 : min B.amplitude (min B.inputRadius B.parameterRadius) ≤ B.inputRadius :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact (div_le_div_iff₀ (b := (2 : ℝ)) (d := (2 : ℝ)) (by norm_num) (by norm_num)).mpr
      (by linarith)
  have hδb3 : δb ≤ B.parameterRadius / 2 := by
    rw [hδbdef]
    have h1 : min B.amplitude (min B.inputRadius B.parameterRadius) ≤ B.parameterRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact (div_le_div_iff₀ (b := (2 : ℝ)) (d := (2 : ℝ)) (by norm_num) (by norm_num)).mpr
      (by linarith)
  obtain ⟨C₀, hC₀1, hmotion⟩ := layerPoint_motion A hδbpos
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hC₀log : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀1
  set nmax : ℕ := ((layerRequestPlan X C hC A word R').working).derivatives.sup List.length with hnmax
  obtain ⟨T₀, K₀, hT₀1, hK₀, habsgrow⟩ :=
    exists_log_absorb (Real.log M₁ + (nmax : ℝ) * Real.log (((nmax : ℕ) : ℝ) + 1) +
      (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * (Real.log C₀ + 1))
      ((nmax : ℝ) * ((m + 1 : ℕ) : ℝ)) T.commonBound T.commonBound_positive
  obtain ⟨U, hU⟩ : ∃ U, ∀ v ≥ U, T.geometry_error.value v ≤ 1 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num)))
  have hmlt : m - 1 < m := by omega
  set last : Fin m := ⟨m - 1, hmlt⟩ with hlastdef
  set H₀ : RateThreshold m := ⟨(List.ofFn fun j : Fin m => (RateExpression.logarithm j, T₀)) ++
    ((RateExpression.logarithm last, Real.exp U) :: allGapComparisons m 0)⟩ with hH₀def
  have hmem_log : ∀ j : Fin m, (RateExpression.logarithm j, T₀) ∈ H₀.comparisons := by
    intro j
    exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hmem_last : (RateExpression.logarithm last, Real.exp U) ∈ H₀.comparisons := by
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hmem_gap : ∀ a b : Fin m, a < b → (gapExpression a b, 0) ∈ H₀.comparisons := by
    intro a b hab
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
      (mem_allGapComparisons.mpr ⟨a, b, hab, rfl⟩)))
  refine ⟨K₀, H₀, hK₀, ?_, ?_⟩
  · intro e he
    simp only [hH₀def, List.mem_append, List.mem_cons, List.mem_ofFn] at he
    rcases he with ⟨j, rfl⟩ | rfl | he
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨a, b, hab, rfl⟩ := mem_allGapComparisons.mp he
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b hab
      exact ⟨t, ht, hte.symm⟩
  intro i sign j α _ hcentral word' hword z hz admitted hr
  set T' : PacketTest F n b ((layerRequestPlan X C hC A word R').working) := T.test i with hT'def
  set u : ℝ := z.re with hudef
  -- Readiness facts at `u`.
  have hstart : T'.path.start < u := by
    have h1 := hz.1.1
    rw [T'.geometry.common_start] at h1
    exact lt_of_le_of_lt T'.geometry.path_start h1
  have hlast : T'.path.smallestNode = last := by
    apply Fin.ext
    have hsl := T'.path.smallest_last
    simp only [hlastdef]
    omega
  have hT₀ : T₀ ≤ T'.path.referenceLog j u :=
    hr (RateExpression.logarithm j, T₀) (hmem_log j)
  have hUle : U ≤ u := by
    have h1 : Real.exp U ≤ T'.path.referenceLog last u :=
      hr (RateExpression.logarithm last, Real.exp U) hmem_last
    rw [← hlast, T'.path.smallest_log u hstart, Real.exp_le_exp] at h1
    exact h1
  have herr : T'.geometry.error.value u ≤ 1 := (T.geometry_error_bound i u (T'.cut_le_re_of_mem_room hz.1)).trans (hU u hUle)
  have hgap : ∀ a b : Fin m, a < b → T'.path.referenceLog b u ≤ T'.path.referenceLog a u := by
    intro a b hab
    have h1 : (0 : ℝ) ≤ RateExpression.eval T'.path (gapExpression a b) u :=
      hr (gapExpression a b, 0) (hmem_gap a b hab)
    have h2 : RateExpression.eval T'.path (gapExpression a b) u =
        T'.path.referenceLog a u - T'.path.referenceLog b u := by
      simp only [gapExpression, RateExpression.eval, neg_one_mul]
      ring
    rw [h2] at h1
    linarith
  -- The label is at most the leading node, and the raw jets are the independent
  -- jets of the central function at the test input.
  have hjlead : j ≤ layerLeadNode A := by
    unfold layerLabelCentral at hcentral
    rcases hcentral with h0 | ⟨-, hle⟩
    · exact Fin.le_def.mpr (by omega)
    · exact Fin.le_def.mpr hle
  obtain ⟨hx₀mem, hjet⟩ := layerCentral_jet_eq X C hC A word (hE i) hcentral admitted
  rw [layerChartData_point] at hjet
  have hx₀ord : complexOrdinaryPart (T'.input z) ∈ (layerChartData A).ordinaryDomain := hx₀mem.1
  -- The test input's ordinary value lies in the plan room, so the bounded point
  -- of the test input lies in the unit library box.
  have hzr := T'.room_ordinary_range hz.1
  have hplan : T'.ordinary.value z ∈ layerPlanRoom X C hC A word
      (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working :=
    fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _) hzr.2
  obtain ⟨hboxord, hboxbd⟩ := hplan.1
  have hmargin : 0 ≤ layerBoxMargin B A := le_max_left _ _
  have hord : complexOrdinaryPart (T'.input z) = T'.ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hb2def : ((layerBaseChartData A).point (T'.input z)).2 =
      layerBoundedPointAt (layerChartData A) (T'.ordinary.value z) := by
    rw [← hord]
    rfl
  have hb1 : ((layerBaseChartData A).point (T'.input z)).2 ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius := by
    rw [hb2def]
    exact layerBoundedBox_mono (by linarith) (by linarith) (by linarith) hboxbd
  -- The scales of the band determination at the test input are the chart scales,
  -- bounded by `exp (L_j u + 1)` from node `j` on.
  have hbg : ∀ l : Fin m, (T'.geometry.determination sign j).background z l =
      (layerChartExtension A).background (T'.ordinary.value z) l :=
    chartBackground_of_evaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (E' i) sign j z
      hz.1
  have hscale : ∀ l : Fin m, flagScales (layerChartExtension A) (T'.input z) l =
      (T'.geometry.determination sign j).scale l z :=
    flagScales_input_eq_scale (layerChartExtension A) T' hz.1 hbg
  set W : ℝ := Real.exp (T'.path.referenceLog j u + 1) with hWdef
  have hLj1 : 0 ≤ T'.path.referenceLog j u + 1 := by linarith
  have hW1 : 1 ≤ W := by
    rw [hWdef]
    have h0 := Real.exp_le_exp_of_le hLj1
    rwa [Real.exp_zero] at h0
  have hscaleW : ∀ l : Fin m, j ≤ l →
      ‖flagScales (layerBaseExtension D) (T'.input z) l‖ ≤ W := by
    intro l hjl
    have hexpr : ‖(T'.geometry.determination sign j).scale l z‖ =
        Real.exp (((T'.geometry.determination sign j).logarithm l z).re) := by
      have hdef : (T'.geometry.determination sign j).scale l z =
          Complex.exp ((T'.geometry.determination sign j).logarithm l z) := rfl
      rw [hdef, Complex.norm_exp]
    have har := T'.geometry.angular_real sign j l z hjl hz.1
    have hLmon : T'.path.referenceLog l u ≤ T'.path.referenceLog j u := by
      rcases lt_or_eq_of_le hjl with hjlt | hjeq
      · linarith [hgap j l hjlt]
      · subst hjeq
        exact le_rfl
    have hre : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog j u + 1 := by linarith [abs_le.mp har, herr]
    calc ‖flagScales (layerBaseExtension D) (T'.input z) l‖
        = ‖flagScales (layerChartExtension A) (T'.input z) l‖ := rfl
      _ = ‖(T'.geometry.determination sign j).scale l z‖ := by rw [hscale l]
      _ = Real.exp (((T'.geometry.determination sign j).logarithm l z).re) := hexpr
      _ ≤ Real.exp (T'.path.referenceLog j u + 1) := Real.exp_le_exp_of_le hre
      _ = W := rfl
  -- The Cauchy ball around the test input.
  set r : ℝ := 1 / (C₀ * W) ^ (m + 1) with hrdef
  have hCWpos : 0 < (C₀ : ℝ) * W := mul_pos hC₀pos (Real.exp_pos _)
  have hrpos : 0 < r := by
    rw [hrdef]
    exact div_pos one_pos (pow_pos hCWpos _)
  have hball₀ : complexOrdinaryPart (T'.input z) ∈
      Metric.ball (complexify b) (layerChartRadius A) := by
    have h := LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) (layerChartRadius_pos A)
    exact (h hx₀ord).2
  have hball : ∀ x : ComplexSpace (n + k), ‖x - T'.input z‖ < r →
      complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
      ‖((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point (T'.input z)).1‖ <
        1 / 2 ∧
      ‖((layerBaseChartData A).point x).2 - ((layerBaseChartData A).point (T'.input z)).2‖ < δb :=
    fun x hx => hmotion j hjlead W hW1 (T'.input z) x hball₀ hscaleW hx
  -- The bounded point of the passage stays in the enlarged library box on the ball.
  have hball32 : ∀ x : ComplexSpace (n + k), ‖x - T'.input z‖ < r →
      ((layerBaseChartData A).point x).2 ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius)
          (3 / 2 * B.parameterRadius) := by
    intro x hx
    obtain ⟨-, -, hc2⟩ := hball x hx
    set w := ((layerBaseChartData A).point x).2 with hwdef
    set w₀ := ((layerBaseChartData A).point (T'.input z)).2 with hw₀def
    obtain ⟨hb1a, hb1b, hb1c, hb1d⟩ := hb1
    have hd : ‖w - w₀‖ < δb := hc2
    have hd1 : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub]
      exact norm_fst_le _
    have hd2 : ‖w.2.1 - w₀.2.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub, ← Prod.snd_sub]
      exact (norm_fst_le _).trans (norm_snd_le _)
    have hd3 : ‖w.2.2.1 - w₀.2.2.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub, ← Prod.snd_sub, ← Prod.snd_sub]
      exact ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _)
    have hd4 : ‖w.2.2.2 - w₀.2.2.2‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.snd_sub, ← Prod.snd_sub, ← Prod.snd_sub]
      exact ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e1 : ‖w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := by
        have h1 : w.1 - w₀.1 + w₀.1 = w.1 := by abel
        calc ‖w.1‖ = ‖w.1 - w₀.1 + w₀.1‖ := by rw [h1]
          _ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := norm_add_le _ _
      linarith
    · have e2 : ‖w.2.1‖ ≤ ‖w.2.1 - w₀.2.1‖ + ‖w₀.2.1‖ := by
        have h1 : w.2.1 - w₀.2.1 + w₀.2.1 = w.2.1 := by abel
        calc ‖w.2.1‖ = ‖w.2.1 - w₀.2.1 + w₀.2.1‖ := by rw [h1]
          _ ≤ ‖w.2.1 - w₀.2.1‖ + ‖w₀.2.1‖ := norm_add_le _ _
      linarith
    · have e3 : ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ ≤ ‖w.2.2.1 - w₀.2.2.1‖ +
          ‖w₀.2.2.1 - (S.base.stateCenter : ℂ)‖ := by
        have h1 : (w.2.2.1 - w₀.2.2.1) + (w₀.2.2.1 - (S.base.stateCenter : ℂ)) =
            w.2.2.1 - (S.base.stateCenter : ℂ) := by abel
        calc ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖
            = ‖(w.2.2.1 - w₀.2.2.1) + (w₀.2.2.1 - (S.base.stateCenter : ℂ))‖ := by rw [h1]
          _ ≤ ‖w.2.2.1 - w₀.2.2.1‖ + ‖w₀.2.2.1 - (S.base.stateCenter : ℂ)‖ := norm_add_le _ _
      linarith
    · have e4 : ‖w.2.2.2 - complexify S.base.parameterCenter‖ ≤ ‖w.2.2.2 - w₀.2.2.2‖ +
          ‖w₀.2.2.2 - complexify S.base.parameterCenter‖ := by
        have h1 : (w.2.2.2 - w₀.2.2.2) +
            (w₀.2.2.2 - complexify S.base.parameterCenter) =
            w.2.2.2 - complexify S.base.parameterCenter := by abel
        calc ‖w.2.2.2 - complexify S.base.parameterCenter‖
            = ‖(w.2.2.2 - w₀.2.2.2) +
              (w₀.2.2.2 - complexify S.base.parameterCenter)‖ := by rw [h1]
          _ ≤ ‖w.2.2.2 - w₀.2.2.2‖ +
              ‖w₀.2.2.2 - complexify S.base.parameterCenter‖ := norm_add_le _ _
      linarith
  have hball2 : ∀ x : ComplexSpace (n + k), ‖x - T'.input z‖ < r →
      ((layerBaseChartData A).point x).2 ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) :=
    fun x hx => layerBoundedBox_mono (by linarith [B.amplitude_positive])
      (by linarith [B.input_positive]) (by linarith [B.parameter_positive]) (hball32 x hx)
  -- The central function is analytic and bounded by `M₁` on the ball.
  set f : ComplexSpace (n + k) → ℂ :=
    fun y => layerComplexJet Φ C word ((layerBaseChartData A).point y) with hfdef
  have hq₀ : ((layerBaseChartData A).point (T'.input z)).1 ∈
      clockSector Φ.sectorThreshold Φ.sectorSlope := by
    have h := hx₀mem.2
    rw [layerChartData_point] at h
    exact h.1
  have hballnorm : ∀ y ∈ Metric.ball (T'.input z) r, ‖y - T'.input z‖ < r := by
    intro y hy
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  have hana : AnalyticOnNhd ℂ f (Metric.ball (T'.input z) r) := by
    intro y hy
    obtain ⟨hordx, hc1, -⟩ := hball y (hballnorm y hy)
    refine analyticAt_layerCentral_outer Φ (layerBaseChartData A) word hordx ⟨?_, ?_⟩
    · refine Φ.sector_margin _ hq₀ (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hc1 (by norm_num)
    · exact hball2 y (hballnorm y hy)
  have hbound : ∀ y ∈ Metric.ball (T'.input z) r, ‖f y‖ ≤ M₁ := by
    intro y hy
    have hd := hballnorm y hy
    obtain ⟨-, hc1, hc2⟩ := hball y hd
    exact le_trans (hM _ hq₀ _ hc1 (hball32 y hd)) (le_max_right _ _)
  -- Cauchy's estimate for the independent jets.
  have hdelta : 0 < r / ((word'.length : ℝ) + 1) := div_pos hrpos (by positivity)
  have hjetball : ‖complexIndependentJet word' f (T'.input z)‖ ≤
      M₁ / (r / ((word'.length : ℝ) + 1)) ^ word'.length := by
    refine Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbound word'
      hdelta ?_
    refine Metric.mem_ball.mpr ?_
    have h2 : ((word'.length : ℝ)) * (r / ((word'.length : ℝ) + 1)) < r := by
      calc ((word'.length : ℝ)) * (r / ((word'.length : ℝ) + 1))
          = r * ((word'.length : ℝ) / ((word'.length : ℝ) + 1)) := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).mpr (by linarith)) hrpos
        _ = r := by ring
    rw [dist_self]
    linarith
  -- The logarithmic bound and its absorption by the inward buffer.
  have hCW1 : 1 ≤ (C₀ : ℝ) * W := one_le_mul_of_one_le_of_one_le hC₀1 hW1
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact (div_le_one (pow_pos hCWpos _)).mpr (one_le_pow₀ hCW1)
  have hNwle : (word'.length : ℝ) ≤ (nmax : ℝ) := Nat.cast_le.mpr (Finset.le_sup hword)
  have hlogB : Real.log (M₁ / (r / ((word'.length : ℝ) + 1)) ^ word'.length) =
      Real.log M₁ + (word'.length : ℝ) * Real.log (((word'.length : ℝ) + 1)) +
        (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (Real.log C₀ + T'.path.referenceLog j u + 1) := by
    have hNw1 : (0 : ℝ) < (word'.length : ℝ) + 1 := by positivity
    have hWpos : 0 < W := Real.exp_pos _
    have hCW : 0 < C₀ * W := mul_pos hC₀pos hWpos
    have hrne : r ≠ 0 := ne_of_gt hrpos
    have hlogr : Real.log r = -((m + 1 : ℕ) : ℝ) * (Real.log C₀ + T'.path.referenceLog j u + 1) := by
      rw [hrdef, Real.log_div one_ne_zero (pow_ne_zero _ hCW.ne'), Real.log_one, Real.log_pow,
        Real.log_mul hC₀pos.ne' hWpos.ne', hWdef, Real.log_exp]
      ring
    rw [Real.log_div hM₁pos.ne' (pow_ne_zero _ (div_ne_zero hrne hNw1.ne')), Real.log_pow,
      Real.log_div hrne hNw1.ne', hlogr]
    ring
  have hlogmain : Real.log (max 1 ‖complexIndependentJet word' f (T'.input z)‖) ≤
      Real.log M₁ + (word'.length : ℝ) * Real.log (((word'.length : ℝ) + 1)) +
        (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log C₀ +
        (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) +
        (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) * T'.path.referenceLog j u := by
    have hx1 : (r / ((word'.length : ℝ) + 1)) ^ word'.length ≤ 1 := by
      refine pow_le_one₀ (div_nonneg hrpos.le (by positivity)) ?_
      exact (div_le_one (by positivity)).mpr
        (by have := Nat.cast_nonneg (α := ℝ) word'.length; linarith [hr1])
    have hB1 : 1 ≤ M₁ / (r / ((word'.length : ℝ) + 1)) ^ word'.length :=
      (one_le_div_iff).mpr (Or.inl ⟨pow_pos (div_pos hrpos (by positivity)) word'.length, by linarith [hx1, hM₁1]⟩)
    have h1 := Real.log_le_log (by positivity)
      (max_le hB1 hjetball)
    rw [hlogB] at h1
    rw [show (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) *
        (Real.log C₀ + T'.path.referenceLog j u + 1) =
        (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log C₀ +
          (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) +
          (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) * T'.path.referenceLog j u from by ring] at h1
    linarith
  have t1 : (word'.length : ℝ) * Real.log (((word'.length : ℝ) + 1)) ≤
      (nmax : ℝ) * Real.log (((nmax : ℕ) : ℝ) + 1) := by
    have hstep : (word'.length : ℝ) * Real.log (((word'.length : ℝ) + 1)) ≤
        (word'.length : ℝ) * Real.log (((nmax : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith [hNwle]))
        (by positivity)
    exact le_trans hstep (mul_le_mul_of_nonneg_right hNwle
      (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (nmax : ℕ); linarith)))
  have t2a : (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log C₀ ≤
      (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log C₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNwle (by positivity))
      hC₀log
  have t2b : (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hNwle (by positivity)
  have t3 : (word'.length : ℝ) * ((m + 1 : ℕ) : ℝ) * T'.path.referenceLog j u ≤
      (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * T'.path.referenceLog j u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNwle (by positivity))
      (by linarith)
  have hbuffer : Real.exp (T'.path.referenceLog j u) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j u) (T'.geometry.sidePower + 1)) ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    have hib := T'.geometry.inward_buffer sign j z hz.1 hz.2
    have hsum : 0 ≤ T'.geometry.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale i z).re) := by
      refine mul_nonneg T'.geometry.sideWeight_positive.le ?_
      refine Finset.sum_nonneg fun i hi => ?_
      have hji : j ≤ i := le_of_lt (Finset.mem_filter.mp hi).2
      have hpos := T'.geometry.retained_buffer sign j i z hji hz.1
      have hL := T'.geometry.reference_positive sign j i u hz.1.1
      have hgt : 0 < T'.path.scale i u / (1 + T'.path.referenceLog i u) ^ T'.geometry.bufferPower :=
        div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      linarith
    have hscaleexp : T'.path.scale j u = Real.exp (T'.path.referenceLog j u) := rfl
    have hcG : 0 < T'.geometry.constant * Real.rpow (T'.path.referenceLog j u)
        (T'.geometry.sidePower + 1) :=
      mul_pos T'.geometry.constant_positive
        (Real.rpow_pos_of_pos (by linarith) _)
    have hdiv : Real.exp (T'.path.referenceLog j u) /
        (T.commonBound * Real.rpow (T'.path.referenceLog j u) (T'.geometry.sidePower + 1)) ≤
        Real.exp (T'.path.referenceLog j u) /
          (T'.geometry.constant * Real.rpow (T'.path.referenceLog j u)
            (T'.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (by positivity) hcG
        (mul_le_mul_of_nonneg_right (T.geometry_bound i)
          (Real.rpow_nonneg (by linarith) _))
    rw [hscaleexp] at hib
    linarith
  rw [hjet word']
  refine le_trans hlogmain ?_
  have hgrow := habsgrow (T'.path.referenceLog j u)
    (((T'.geometry.determination sign j).scale j z).re) T'.geometry.sidePower hT₀
    T'.geometry.sidePower_upper hbuffer
  rw [show (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * (Real.log C₀ + 1) =
      (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log C₀ +
        (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) from by ring] at hgrow
  exact le_trans (by linarith [t1, t2a, t2b, t3, hgrow]) hgrow

end Hilbert16.OneRateLayers
