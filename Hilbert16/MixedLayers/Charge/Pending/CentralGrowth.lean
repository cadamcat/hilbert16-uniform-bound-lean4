import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityCentralJetEq
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityPrefixJetEq
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Raw growth of the central labels of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

private theorem centralGrowth_coefficientBox_of_near {S : MixedSpec} {am ir pr d : ℝ}
    {x y : MixedCoefficientPoint S} (hx : x ∈ mixedCoefficientBox S am ir pr)
    (hd : ‖y - x‖ ≤ d) :
    y ∈ mixedCoefficientBox S (am + d) (ir + d) (pr + d) := by
  have h1 : ‖y.1 - x.1‖ ≤ d := (norm_fst_le (y - x)).trans hd
  have h2 : ‖y.2.1 - x.2.1‖ ≤ d :=
    ((norm_fst_le (y - x).2).trans (norm_snd_le (y - x))).trans hd
  have h3 : ‖y.2.2.1 - x.2.2.1‖ ≤ d :=
    (((norm_fst_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans
      (norm_snd_le (y - x))).trans hd
  have h4 : ‖y.2.2.2 - x.2.2.2‖ ≤ d :=
    (((norm_snd_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans
      (norm_snd_le (y - x))).trans hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ‖y.1‖ = ‖(y.1 - x.1) + x.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - x.1‖ + ‖x.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.1]
  · calc
      ‖y.2.1‖ = ‖(y.2.1 - x.2.1) + x.2.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.2.1 - x.2.1‖ + ‖x.2.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.2.1]
  · calc
      ‖y.2.2.1 - (S.stateCenter : ℂ)‖ =
          ‖(y.2.2.1 - x.2.2.1) + (x.2.2.1 - (S.stateCenter : ℂ))‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.1 - x.2.2.1‖ + ‖x.2.2.1 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
      _ < ir + d := by linarith [hx.2.2.1]
  · calc
      ‖y.2.2.2 - complexify S.parameterCenter‖ =
          ‖(y.2.2.2 - x.2.2.2) + (x.2.2.2 - complexify S.parameterCenter)‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.2 - x.2.2.2‖ + ‖x.2.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      _ < pr + d := by linarith [hx.2.2.2]

/- Proof sketch. Verbatim as `layer_centralRoomGrowth` (OneRateLayers/Pending/CentralRoomGrowth.lean), with the
following replacements. Plan room: `fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array
hC _) ((T'.room_ordinary_range hz.1).2)` puts `w₀ := complexOrdinaryPart x₀` in `X.boxRoom`, hence (`X.boxRoom_sub`) in
`ball (fun i => (b i : ℂ)) X.radius` with the coefficient point `(X.data.point x₀).2` in the `1×` box. (1) Jet identity
`X.central_jet_eq array (hE i) hc admitted` (Charge/Pending/JetIdentity.lean): `x₀ ∈ mixedCentralDomain X.passage
X.data`, so `q₀ := (X.data.point x₀).1 ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius`
(`P := X.passage`), and the jet is `complexIndependentJet word' f x₀` with `f x := mixedComplexJet P C word
(X.data.point x)`. `j ≤ mixedLeadNode A` from `hc`. (3) Scales as in the layer sketch, with
`chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i)` and `flagScales_input_eq_scale X.extension`. (4) Motion:
`X.point_motion` (Charge/Pending/Motion.lean) with `ε := ε₁ := min 1 (δb / 2) / (1 + Sk)`, where
`Sk := ∑ i, ∑ l, |clockCoefficients (A.clockExpression i) l| + 1` and `δb := min B.amplitude (min B.inputRadius
B.parameterRadius) / 2` (`B := mixedTreeSize G`); on the ball of radius `r := ε₁ / (C₀ W)^(m+1)` the ordinary part stays
in `X.data.ordinaryDomain`, the coefficient point moves by `≤ ε₁ ≤ δb` (so it lies in the `3/2` box,
`mixedCoefficientBox_of_near`, PrefixBall.lean), and each clock `flagComplexClock X.extension (A.clockExpression i)
(X.data.clock i) x = ∑ l, c^{(i)}_l Z_l x + o_i (ord x)` (`MixedChartData.point`, `flagComplexClock`) moves by
`≤ (∑ l, |c^{(i)}_l|) ε₁ + ε₁ < 1/2`: the coefficients of both clocks vanish below the leading node and hence below `j`
(`X.clock_lead`). With the max norm on `ℂ × ℂ`, `‖(X.data.point x).1 - q₀‖ < 1/2`; `X.passage.margin q₀` puts it in
the outer comparable domain, `analyticAt_mixedCentral_outer` (Pending/MixedPassageJetBound.lean) gives analyticity and
`X.passage.exists_jet_bound C word` gives `‖f x‖ ≤ M₁ := max 1 M`. (5)–(6) Cauchy (`complexIndependentJet_bound_of_ball`
with `δ := r / (Nw + 1)`) and absorption (`exists_log_absorb` with `Aa := Real.log M₁ + nmax * Real.log (nmax + 1) +
nmax * (-Real.log ε₁ + (m + 1) * (Real.log C₀ + 1))`, `cc := nmax * (m + 1)`) exactly as in the layer sketch. -/
set_option maxHeartbeats 1600000
/-- Up to the leading node the raw jets of a re-evaluated charge chart grow on
whole bands below their sides at one constant and threshold of the family: Cauchy
estimates for the passage jets on balls of radius `exp (-C L_j)` about the test input
(the passage is bounded on the outer comparable domain, `P.margin`), absorbed by the
inward buffer. Source: `08-mixed.tex:209–305`; `07-regular.tex:528–557`. -/
theorem MixedChargeChart.centralRoomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (X.LabelCentral array) := by
  obtain ⟨M, hM⟩ := X.passage.exists_jet_bound C word
  let M₁ : ℝ := max 1 M
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁
  have hMle : M ≤ M₁ := le_max_right _ _
  let B := mixedTreeSize G
  let δb : ℝ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2
  have hδb : 0 < δb := by
    have hi : 0 < min B.inputRadius B.parameterRadius := lt_min B.input_positive B.parameter_positive
    have ha : 0 < min B.amplitude (min B.inputRadius B.parameterRadius) := lt_min B.amplitude_positive hi
    dsimp [δb]
    exact half_pos ha
  have hδba : δb ≤ B.amplitude / 2 := by
    dsimp [δb]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδbi : δb ≤ B.inputRadius / 2 := by
    dsimp [δb]
    exact (div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num))
  have hδbp : δb ≤ B.parameterRadius / 2 := by
    dsimp [δb]
    exact (div_le_div_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num))
  let Sk : ℝ := (∑ i : Fin 2, ∑ l : Fin m, |clockCoefficients (A.clockExpression i) l|) + 1
  have hSk : 1 ≤ Sk := by
    dsimp [Sk]
    have hs : 0 ≤ ∑ i : Fin 2, ∑ l : Fin m, |clockCoefficients (A.clockExpression i) l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hSkpos : 0 < Sk := lt_of_lt_of_le zero_lt_one hSk
  obtain ⟨C₀, hC₀, hmotion⟩ := X.point_motion
  let ε₁ : ℝ := min (1 / 4) (δb / 2) / Sk
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁quarter : ε₁ ≤ 1 / 4 := by
    dsimp [ε₁]
    have hone : (1 / 4 : ℝ) ≤ (1 / 4) * Sk := by
      calc
        (1 / 4 : ℝ) = (1 / 4) * 1 := by ring
        _ ≤ (1 / 4) * Sk := mul_le_mul_of_nonneg_left hSk (by norm_num)
    apply (div_le_iff₀ hSkpos).2
    exact (min_le_left _ _).trans hone
  have hε₁δb : ε₁ ≤ δb := by
    dsimp [ε₁]
    apply (div_le_iff₀ hSkpos).2
    have hmin : min (1 / 4 : ℝ) (δb / 2) ≤ δb / 2 := min_le_right _ _
    have hhalf : δb / 2 ≤ δb := by linarith
    have hδbSk : δb ≤ δb * Sk := by
      calc
        δb = δb * 1 := by ring
        _ ≤ δb * Sk := mul_le_mul_of_nonneg_left hSk hδb.le
    calc
      min (1 / 4 : ℝ) (δb / 2) ≤ δb / 2 := hmin
      _ ≤ δb := hhalf
      _ ≤ δb * Sk := hδbSk
  have hε₁le : ε₁ ≤ 1 := by linarith [hε₁quarter]
  let Rw := (X.plan array R').working
  let nmax : ℕ := Rw.derivatives.sup List.length
  obtain ⟨T₀, K₀, hT₀, hK₀, habsorb⟩ :=
    exists_log_absorb
      (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1)))
      ((nmax : ℝ) * ((m : ℝ) + 1)) T.commonBound T.commonBound_positive
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  have hm : 0 < m := X.nodes_pos
  let last : Fin m := ⟨m - 1, by omega⟩
  let H₀ : RateThreshold m := ⟨
    (T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
      (List.finRange m).map (fun j => (.logarithm j, T₀))) ++
      [(.logarithm last, Real.exp U)]⟩
  have hH₀ : ∀ e ∈ H₀.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
      (List.finRange m).map (fun j => (.logarithm j, T₀))) ++
      [(.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
        exact ⟨t, ht, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, hte.symm⟩
  refine ⟨K₀, H₀, hK₀, hH₀, ?_⟩
  intro i sign j α _ hc word' hword z hz admitted hready
  let T' := T.test i
  have hzRoom : z ∈ (T'.geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain (T'.geometry.room sign j) hz
  have hjlead : j ≤ mixedLeadNode A := by
    unfold MixedChargeChart.LabelCentral at hc
    rcases hc with hj0 | ⟨_, hj⟩
    · apply Fin.le_def.mpr
      simp [hj0]
    · exact hj
  classical
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hjetId := X.central_jet_eq array (hE i) hc admitted
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [T'.geometry.common_start] at hzstart
    exact lt_of_le_of_lt T'.geometry.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U ≤ T'.path.referenceLog last z.re := by
    have h := hready (.logarithm last, Real.exp U) (by
      change (.logarithm last, Real.exp U) ∈
        (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
          (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
          [(.logarithm last, Real.exp U)]
      apply List.mem_append_right
      simp)
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    exact h
  have hzU : U ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : T'.geometry.error.value z.re ≤ 1 := by
    exact (T.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hzRoom)).trans (hU z.re hzU).le
  have hLj : 1 < T'.path.referenceLog j z.re :=
    T'.geometry.reference_positive sign j j z.re hzRoom.1
  have hLjready : T₀ ≤ T'.path.referenceLog j z.re := by
    have h := hready (.logarithm j, T₀) (by
      change (.logarithm j, T₀) ∈
        (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
          (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
          [(.logarithm last, Real.exp U)]
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    change T₀ ≤ T'.path.referenceLog j z.re at h
    exact h
  have hOrdEq : complexOrdinaryPart x₀ = T'.ordinary.value z := by
    funext q
    simp [x₀, PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hplanRoom := fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
    (X.germ_mem_planRoom array _) ((T'.room_ordinary_range hzRoom).2)
  have hplanBox := X.boxRoom_sub hplanRoom.1
  have hOrdBall : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius := by
    simpa [hOrdEq] using hplanBox.1.2
  have hcoeff₀ : (X.data.point x₀).2 ∈
      mixedCoefficientBox S B.amplitude B.inputRadius B.parameterRadius := by
    simpa [MixedChargeChart.data, MixedChartData.restrict, MixedChartData.point,
      FlagOrdinaryExtension.restrict, hOrdEq, B]
      using hplanBox.2
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      X.extension.background (T'.ordinary.value z) l :=
    chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i) sign j z hzRoom
  have hscalesEq : ∀ l, flagScales X.extension x₀ l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.extension T' hzRoom hbg l
  have hLnonneg : 0 ≤ T'.path.referenceLog j z.re := by linarith
  have hscales : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤
      Real.exp (T'.path.referenceLog j z.re + 1) := by
    intro l hjl
    rw [hscalesEq l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hgap : 0 ≤ T'.path.referenceLog j z.re - T'.path.referenceLog l z.re := by
      by_cases heq : j = l
      · subst l
        simp
      · have hltval : j.val < l.val := by
          have hleval := Fin.le_def.mp hjl
          have hneval : j.val ≠ l.val := fun h => heq (Fin.ext h)
          omega
        have hlt : j < l := Fin.lt_def.mpr hltval
        obtain ⟨e, he, heq⟩ := T.gap_comparisons j l hlt
        have hmem : (e.1, max e.2 0) ∈ H₀.comparisons := by
          change (e.1, max e.2 0) ∈
            (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
              (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
              [(.logarithm last, Real.exp U)]
          exact List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        have h := hready (e.1, max e.2 0) hmem
        change max e.2 0 ≤ e.1.eval T'.path z.re at h
        rw [heq] at h
        change max e.2 0 ≤ T'.path.referenceLog j z.re +
          (-1) * T'.path.referenceLog l z.re at h
        have hzero : 0 ≤ max e.2 0 := le_max_right _ _
        linarith
    have hangular := T'.geometry.angular_real sign j l z hjl hzRoom
    have hlogupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
      have := (abs_le.mp hangular).2
      linarith
    have hgap' : T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by linarith
    linarith
  let W : ℝ := Real.exp (T'.path.referenceLog j z.re + 1)
  have hW : 1 ≤ W := by
    dsimp [W]
    have h' : Real.exp 0 ≤ Real.exp (T'.path.referenceLog j z.re + 1) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa using h'
  let r : ℝ := ε₁ / (C₀ * W) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hxcentral := hjetId.1
  let f : ComplexSpace (n + k) → ℂ :=
    fun x => mixedComplexJet X.passage C word (X.baseData.point x)
  have hpointEq : X.data.point = X.baseData.point := by
    funext x
    rfl
  have hcentralBound :
      AnalyticOnNhd ℂ f (Metric.ball x₀ r) ∧
        ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ := by
    have hηscales : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W := by
      intro l hjl
      simpa [W] using hscales l hjl
    have hcoeff0' : (X.baseData.point x₀).2 ∈
        mixedCoefficientBox S B.amplitude B.inputRadius B.parameterRadius := by
      simpa only [hpointEq] using hcoeff₀
    have hclockBound : ∀ x, x ∈ Metric.ball x₀ r →
        ‖(X.baseData.point x).1 - (X.baseData.point x₀).1‖ < 1 / 2 := by
      intro x hx
      have hmove := hmotion j W ε₁ hW hε₁ hε₁le x₀ x hOrdBall hηscales (by
        dsimp [r] at hx ⊢
        simpa only [Metric.mem_ball, dist_eq_norm] using hx)
      rcases hmove with ⟨hxOrd, hxball, hcoeffMove, hclockMove, hscaleMove⟩
      have hscaleBase : ∀ (y : ComplexSpace (n + k)) (l : Fin m),
          flagScales X.baseExtension y l = flagScales X.extension y l := by
        intro y l
        rfl
      have hclockBase : ∀ (i : Fin 2) (y : ComplexSpace (n + k)),
          (X.baseData.clock i).value (complexOrdinaryPart y) =
            (X.data.clock i).value (complexOrdinaryPart y) := by
        intro i y
        simp [MixedChargeChart.data, MixedChartData.restrict, FlagOrdinaryExtension.restrict]
      have hclockDiff : ∀ i : Fin 2,
          ‖flagComplexClock X.baseExtension (A.clockExpression i) (X.baseData.clock i) x -
            flagComplexClock X.baseExtension (A.clockExpression i) (X.baseData.clock i) x₀‖ ≤ 1 / 4 := by
        intro i
        have hsum :
            ‖∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                (flagScales X.extension x l - flagScales X.extension x₀ l)‖ ≤
              ε₁ * ∑ l, |clockCoefficients (A.clockExpression i) l| := by
          calc
            _ ≤ ∑ l, ‖(clockCoefficients (A.clockExpression i) l : ℂ) *
                  (flagScales X.extension x l - flagScales X.extension x₀ l)‖ := norm_sum_le _ _
            _ ≤ ∑ l, |clockCoefficients (A.clockExpression i) l| * ε₁ := by
              apply Finset.sum_le_sum
              intro l hl
              by_cases hjl : j ≤ l
              · rw [norm_mul, Complex.norm_real]
                exact mul_le_mul_of_nonneg_left (hscaleMove l hjl) (abs_nonneg _)
              · have hlj : l < j := lt_of_not_ge hjl
                have hzero : clockCoefficients (A.clockExpression i) l = 0 :=
                  X.clock_lead i l (Fin.lt_of_lt_of_le hlj hjlead)
                simp [hzero]
            _ = ε₁ * ∑ l, |clockCoefficients (A.clockExpression i) l| := by
              rw [← Finset.sum_mul]
              ring
        have hclockSum :
            (∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                flagScales X.extension x l) -
              (∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                flagScales X.extension x₀ l) =
            ∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
              (flagScales X.extension x l - flagScales X.extension x₀ l) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro l hl
          ring
        have hdecomp :
            flagComplexClock X.baseExtension (A.clockExpression i) (X.baseData.clock i) x -
                flagComplexClock X.baseExtension (A.clockExpression i) (X.baseData.clock i) x₀ =
              (∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                (flagScales X.extension x l - flagScales X.extension x₀ l)) +
                ((X.data.clock i).value (complexOrdinaryPart x) -
                  (X.data.clock i).value (complexOrdinaryPart x₀)) := by
          simp only [flagComplexClock]
          have hscalesX : flagScales X.baseExtension x = flagScales X.extension x := by
            funext l
            exact hscaleBase x l
          have hscalesX₀ : flagScales X.baseExtension x₀ = flagScales X.extension x₀ := by
            funext l
            exact hscaleBase x₀ l
          rw [hscalesX, hscalesX₀, hclockBase i x, hclockBase i x₀]
          calc
            _ = (∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                  flagScales X.extension x l) -
                (∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                  flagScales X.extension x₀ l) +
                ((X.data.clock i).value (complexOrdinaryPart x) -
                  (X.data.clock i).value (complexOrdinaryPart x₀)) := by ring
            _ = _ := by rw [hclockSum]
        have hcoeffsum :
            (∑ l, |clockCoefficients (A.clockExpression i) l|) + 1 ≤ Sk := by
          dsimp [Sk]
          have hsingle := Finset.single_le_sum
            (f := fun d : Fin 2 => ∑ l, |clockCoefficients (A.clockExpression d) l|)
            (fun d hd => Finset.sum_nonneg fun l hl => abs_nonneg _)
            (Finset.mem_univ i)
          linarith
        calc
          _ = ‖(∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                (flagScales X.extension x l - flagScales X.extension x₀ l)) +
              ((X.data.clock i).value (complexOrdinaryPart x) -
                (X.data.clock i).value (complexOrdinaryPart x₀))‖ := by rw [hdecomp]
          _ ≤ ‖∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
                (flagScales X.extension x l - flagScales X.extension x₀ l)‖ +
              ‖(X.data.clock i).value (complexOrdinaryPart x) -
                (X.data.clock i).value (complexOrdinaryPart x₀)‖ := norm_add_le _ _
          _ ≤ ε₁ * ∑ l, |clockCoefficients (A.clockExpression i) l| + ε₁ :=
            add_le_add hsum (hclockMove i)
          _ ≤ Sk * ε₁ := by
            have := mul_le_mul_of_nonneg_left hcoeffsum (le_of_lt hε₁)
            nlinarith [this]
          _ = min (1 / 4 : ℝ) (δb / 2) := by
            dsimp [ε₁]
            rw [mul_div_cancel₀ _ hSkpos.ne']
          _ ≤ 1 / 4 := min_le_left _ _
      have h0 := hclockDiff 0
      have h1 := hclockDiff 1
      simpa [MixedChartData.point, Prod.norm_def] using max_lt
        (lt_of_le_of_lt h0 (by norm_num)) (lt_of_le_of_lt h1 (by norm_num))
    refine ⟨?_, ?_⟩
    · intro x hx
      have hmove := hmotion j W ε₁ hW hε₁ hε₁le x₀ x hOrdBall hηscales (by
        dsimp [r] at hx ⊢
        simpa only [Metric.mem_ball, dist_eq_norm] using hx)
      rcases hmove with ⟨hxOrd, hxball, hcoeffMove, hclockMove, hscaleMove⟩
      have hcoefBox : (X.baseData.point x).2 ∈
          mixedCoefficientBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius)
            (3 / 2 * B.parameterRadius) := by
        have hbump := centralGrowth_coefficientBox_of_near hcoeff0' (hcoeffMove.trans hε₁δb)
        rcases hbump with ⟨ha, hi, hs, hp⟩
        simp only [mixedCoefficientBox, Set.mem_setOf_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact lt_of_lt_of_le ha (by nlinarith [B.amplitude_positive, hδba])
        · exact lt_of_lt_of_le hi (by nlinarith [B.amplitude_positive, hδbi])
        · exact lt_of_lt_of_le hs (by nlinarith [B.input_positive, hδbi])
        · exact lt_of_lt_of_le hp (by nlinarith [B.parameter_positive, hδbp])
      have hpointClock := hclockBound x hx
      have hq0 : (X.baseData.point x₀).1 ∈
          mixedComparableDomain c₀ X.passage.threshold X.passage.slope X.passage.ratioRadius := by
        exact hjetId.1.2.1
      have hqOuter : (X.baseData.point x).1 ∈
          mixedComparableDomain c₀ X.passage.outerThreshold X.passage.outerSlope
            (2 * X.passage.ratioRadius) := by
        apply X.passage.margin _ hq0
        apply Metric.mem_ball.mpr
        have hlt : ‖(X.baseData.point x).1 - (X.baseData.point x₀).1‖ < 1 := by
          linarith [hpointClock]
        simpa [dist_eq_norm] using hlt
      have hcoef2 : (X.baseData.point x).2 ∈
          mixedCoefficientBox S (2 * B.amplitude) (2 * B.inputRadius)
            (2 * B.parameterRadius) := by
        rcases hcoefBox with ⟨ha, hi, hs, hp⟩
        simp only [mixedCoefficientBox, Set.mem_setOf_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact lt_of_lt_of_le ha (by nlinarith [B.amplitude_positive])
        · exact lt_of_lt_of_le hi (by nlinarith [B.amplitude_positive])
        · exact lt_of_lt_of_le hs (by nlinarith [B.input_positive])
        · exact lt_of_lt_of_le hp (by nlinarith [B.parameter_positive])
      have hanaAt := analyticAt_mixedCentral_outer X.passage X.baseData word hxOrd hqOuter hcoef2
      simpa [f] using hanaAt
    · intro x hx
      have hmove := hmotion j W ε₁ hW hε₁ hε₁le x₀ x hOrdBall hηscales (by
        dsimp [r] at hx ⊢
        simpa only [Metric.mem_ball, dist_eq_norm] using hx)
      rcases hmove with ⟨hxOrd, hxball, hcoeffMove, hclockMove, hscaleMove⟩
      have hcoefBox : (X.baseData.point x).2 ∈
          mixedCoefficientBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius)
            (3 / 2 * B.parameterRadius) := by
        have hbump := centralGrowth_coefficientBox_of_near hcoeff0' (hcoeffMove.trans hε₁δb)
        rcases hbump with ⟨ha, hi, hs, hp⟩
        simp only [mixedCoefficientBox, Set.mem_setOf_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact lt_of_lt_of_le ha (by nlinarith [B.amplitude_positive, hδba])
        · exact lt_of_lt_of_le hi (by nlinarith [B.amplitude_positive, hδbi])
        · exact lt_of_lt_of_le hs (by nlinarith [B.input_positive, hδbi])
        · exact lt_of_lt_of_le hp (by nlinarith [B.parameter_positive, hδbp])
      have hpointClock := hclockBound x hx
      have hq0 : (X.baseData.point x₀).1 ∈
          mixedComparableDomain c₀ X.passage.threshold X.passage.slope X.passage.ratioRadius :=
        hjetId.1.2.1
      have hqOuter : (X.baseData.point x).1 ∈
          mixedComparableDomain c₀ X.passage.outerThreshold X.passage.outerSlope
            (2 * X.passage.ratioRadius) := by
        apply X.passage.margin _ hq0
        apply Metric.mem_ball.mpr
        have hlt : ‖(X.baseData.point x).1 - (X.baseData.point x₀).1‖ < 1 := by
          linarith [hpointClock]
        simpa [dist_eq_norm] using hlt
      have hbound := hM (X.baseData.point x₀).1 hq0 (X.baseData.point x)
        hpointClock hcoefBox
      exact (hbound.trans hMle)
  have hana := hcentralBound.1
  have hbnd := hcentralBound.2
  let Nw : ℝ := word'.length
  let δ : ℝ := r / (Nw + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hNw1 : 0 < Nw + 1 := by dsimp [Nw]; positivity
  have hNwle : Nw ≤ (nmax : ℝ) := by
    have hwordle : word'.length ≤ Rw.derivatives.sup List.length := Finset.le_sup hword
    change (word'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hdelta_lt : Nw * δ < r := by
    dsimp [δ]
    have hfrac : Nw / (Nw + 1) < 1 := (div_lt_one hNw1).2 (by linarith)
    have hmultiply := mul_lt_mul_of_pos_left hfrac hr
    convert hmultiply using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - Nw * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using (sub_pos.mpr hdelta_lt)
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := f) hana hbnd word' hδ (y := x₀) hcenter
  have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z =
      complexIndependentJet word' f x₀ := by
    simpa [f, hpointEq] using hjetId.2 word'
  have hjetbound : ‖complexIndependentJet word' f x₀‖ ≤
      M₁ * ((Nw + 1) / r) ^ word'.length := by
    calc
      _ ≤ M₁ / δ ^ word'.length := hcauchy
      _ = M₁ * ((Nw + 1) / r) ^ word'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (Nw + 1) / r
  have hQ : 1 ≤ Q := by
    have hden1 : r ≤ 1 := by
      dsimp [r]
      have hpow : 1 ≤ (C₀ * W) ^ (m + 1) := by
        apply one_le_pow₀
        have hprod := mul_le_mul hC₀ hW (by norm_num) (by positivity)
        simpa using hprod
      exact (div_le_one (by positivity)).2 (by nlinarith [hε₁le, hpow])
    dsimp [Q]
    calc
      (1 : ℝ) ≤ Nw + 1 := by
        have hNw : 0 ≤ Nw := by dsimp [Nw]; positivity
        linarith
      _ = (Nw + 1) / 1 := by ring
      _ ≤ (Nw + 1) / r := div_le_div_of_nonneg_left (by positivity) hr hden1
  have hprod : 1 ≤ M₁ * Q ^ word'.length := by
    have hpow : 1 ≤ Q ^ word'.length := one_le_pow₀ hQ
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M₁ * Q ^ word'.length := mul_le_mul hM₁ hpow (by norm_num) (by positivity)
  have hmax : max 1 ‖complexIndependentJet word' f x₀‖ ≤ M₁ * Q ^ word'.length :=
    max_le_iff.mpr ⟨hprod, hjetbound⟩
  have hlogjet : logPlusNorm (complexIndependentJet word' f x₀) ≤
      Real.log M₁ + Nw * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul hM₁pos.ne' (by positivity), Real.log_pow] at hlog
    simpa [Q, Nw] using hlog
  have hlogQ : Real.log Q = Real.log (Nw + 1) - Real.log ε₁ +
      ((m : ℝ) + 1) * (Real.log C₀ + T'.path.referenceLog j z.re + 1) := by
    dsimp [Q, r]
    rw [Real.log_div (by positivity) hr.ne']
    rw [Real.log_div hε₁.ne' (by positivity), Real.log_pow,
      Real.log_mul (lt_of_lt_of_le zero_lt_one hC₀).ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hKterm : 0 ≤ -Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1) := by
    have hepslog : Real.log ε₁ ≤ 0 := Real.log_nonpos hε₁.le hε₁le
    have hC0log : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
    have hC1 : 0 ≤ Real.log C₀ + 1 := by linarith
    have hprod' : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + 1) := mul_nonneg hm1 hC1
    linarith
  have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (nmax : ℝ) := Nat.cast_nonneg _
    linarith
  have hNwNonneg : 0 ≤ Nw := by dsimp [Nw]; positivity
  have hNwlog : 0 ≤ Real.log (Nw + 1) := by
    apply Real.log_nonneg
    linarith
  have hlogbound : logPlusNorm (complexIndependentJet word' f x₀) ≤
      (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
        ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re := by
    rw [hlogQ] at hlogjet
    have hterm1 : Nw * Real.log (Nw + 1) ≤
        (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNwle (Real.log_le_log (by positivity) (by linarith)) hNwlog (by positivity)
    have hterm2 : Nw * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1)) ≤
        (nmax : ℝ) * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1)) :=
      mul_le_mul hNwle le_rfl hKterm (by positivity)
    have hterm3 : Nw * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) ≤
        (nmax : ℝ) * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) :=
      mul_le_mul_of_nonneg_right hNwle (by positivity)
    have hsplit : Nw * (Real.log (Nw + 1) - Real.log ε₁ + ((m : ℝ) + 1) *
          (Real.log C₀ + T'.path.referenceLog j z.re + 1)) =
        Nw * Real.log (Nw + 1) +
          Nw * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1)) +
          Nw * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) := by ring
    rw [hsplit] at hlogjet
    linarith [hlogjet, hterm1, hterm2, hterm3]
  have hbuffer : Real.exp (T'.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
        ((T'.geometry.determination sign j).scale j z).re := by
    have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re := by
      apply Finset.sum_nonneg
      intro l hl
      have hjl : j < l := (Finset.mem_filter.mp hl).2
      have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hzRoom
      have hposlog := T'.geometry.reference_positive sign j l z.re hzRoom.1
      have hpos : 0 < Real.exp (T'.path.referenceLog l z.re) /
          (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
        div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      exact (lt_of_lt_of_le hpos hret).le
    have hpow : 0 < Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
    have hdenOld : 0 < T'.geometry.constant *
        Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
      mul_pos T'.geometry.constant_positive hpow
    have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
    have hfrac : Real.exp (T'.path.referenceLog j z.re) /
        (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) ≤
        Real.exp (T'.path.referenceLog j z.re) /
          (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
    have hleft : 0 ≤ T'.geometry.sideWeight *
        ∑ l ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale l z).re :=
      mul_nonneg T'.geometry.sideWeight_positive.le hsum
    have hinward' := hinward
    rw [FreePath.scale] at hinward'
    have hpartial : Real.exp (T'.path.referenceLog j z.re) /
        (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) ≤
        ((T'.geometry.determination sign j).scale j z).re := by
      calc
        _ ≤ T'.geometry.sideWeight *
            ∑ l ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale l z).re +
              Real.exp (T'.path.referenceLog j z.re) /
                (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
                  (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
        _ ≤ ((T'.geometry.determination sign j).scale j z).re := hinward'
    exact hfrac.trans hpartial
  have hlogAbs :
      (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
          ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re ≤
        K₀ * (Real.exp (T'.path.referenceLog j z.re) /
          (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1))) := by
    exact habsorb (T'.path.referenceLog j z.re)
      (Real.exp (T'.path.referenceLog j z.re) /
        (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1))) T'.geometry.sidePower
      hLjready T'.geometry.sidePower_upper le_rfl
  have hfinal : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
      K₀ * (((T'.geometry.determination sign j).scale j z).re) := by
    rw [hjet]
    calc
      _ ≤ (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
          (nmax : ℝ) * (-Real.log ε₁ + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
            ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re := hlogbound
      _ ≤ K₀ * (Real.exp (T'.path.referenceLog j z.re) /
          (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1))) := hlogAbs
      _ ≤ K₀ * ((T'.geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hbuffer hK₀
  exact hfinal

end Hilbert16.MixedLayers
