import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.Retest.FormalArray
/-!
# Central raw growth of a weighted charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

private theorem centralRoomGrowth_eventually_poly_le_exp (C : ℝ) (P : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have hkey : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have h := hy
    rw [e1] at h
    rw [Real.exp_neg y] at h
    have hmul := mul_le_mul_of_nonneg_right h.le hexp.le
    have heq :
        (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
          Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) := by
      field_simp
    rw [heq] at hmul
    linarith
  have hC : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have hCeq : |C| * (1 + y) ^ P =
      (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]
    simp
  have hle : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem centralRoomGrowth_flagScaleVector_eq_of_equations
    {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let step := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (step^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dif_pos hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dif_neg hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (step^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                have hji : j ≤ i := le_of_not_gt hnot
                have htri := F.triangular i j hji
                exact hzero htri
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

private theorem centralRoomGrowth_locally_represented_of_eq
    {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d} {D₀ : Set ℂ}
    {input : ℂ → ComplexSpace d} (heq : g = h) (E : LiftedEvaluation g D₀ input)
    (z : ℂ) (hz : z ∈ D₀) :
    ∃ (W : Set ℂ) (r : h.Representative), IsOpen W ∧ z ∈ W ∧ h.tag r = E.lift ∧
      ∀ w ∈ W ∩ D₀, input w ∈ h.domain r ∧ ∀ word',
        E.jet word' w = complexIndependentJet word' (h.value r) (input w) := by
  cases heq
  exact E.locally_represented z hz

private theorem centralRoomGrowth_exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → A + c * L ≤ K₀ * G := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (centralRoomGrowth_eventually_poly_le_exp P 6)
  let T₀ : ℝ := max 1 (max 0 L₀)
  let K₀ : ℝ := |A| + |c|
  refine ⟨T₀, K₀, ?_, ?_, ?_⟩
  · dsimp [T₀]
    exact le_max_left _ _
  · dsimp [K₀]
    positivity
  · intro L G s hTL hs hbuffer
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hTL
    have hL₀' : L₀ ≤ L :=
      (le_max_right 0 L₀).trans ((le_max_right 1 (max 0 L₀)).trans hTL)
    have hpoly := hL₀ L hL₀'
    have hpow : L ^ 6 ≤ (1 + L) ^ 6 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hpolyL : P * L ^ 6 ≤ Real.exp L :=
      (mul_le_mul_of_nonneg_left hpow hP.le).trans hpoly
    have hLfloor : L ≤ Real.exp L / (P * L ^ 5) := by
      rw [le_div_iff₀ (mul_pos hP (by positivity))]
      calc
        L * (P * L ^ 5) = P * L ^ 6 := by ring
        _ ≤ Real.exp L := hpolyL
    have hrpow : Real.rpow L (s + 1) ≤ L ^ 5 := by
      calc
        Real.rpow L (s + 1) ≤ Real.rpow L 5 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = L ^ 5 := Real.rpow_natCast L 5
    have hdenOld : 0 < P * Real.rpow L (s + 1) :=
      mul_pos hP (Real.rpow_pos_of_pos (by linarith) _)
    have hdenLe : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
      mul_le_mul_of_nonneg_left hrpow hP.le
    have hfrac : Real.exp L / (P * L ^ 5) ≤
        Real.exp L / (P * Real.rpow L (s + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hLG : L ≤ G := hLfloor.trans (hfrac.trans hbuffer)
    have hG1 : 1 ≤ G := hL1.trans hLG
    have hlinear : A + c * L ≤ |A| + |c| * L :=
      add_le_add (le_abs_self A) (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith))
    have hparts : |A| + |c| * L ≤ |A| * G + |c| * G := by
      have hA : |A| ≤ |A| * G := by
        calc
          |A| = |A| * 1 := by ring
          _ ≤ |A| * G := mul_le_mul_of_nonneg_left hG1 (abs_nonneg A)
      have hc : |c| * L ≤ |c| * G := mul_le_mul_of_nonneg_left hLG (abs_nonneg c)
      linarith
    calc
      A + c * L ≤ |A| + |c| * L := hlinear
      _ ≤ |A| * G + |c| * G := hparts
      _ = K₀ * G := by dsimp [K₀]; ring

/- Proof sketch. The test input is central by the raw root/prefix definition and its local representative formula. Its band
background agrees with the chart background through reevaluation; the triangular scale system identifies chart scales with
the band's determinations. `central_ball` bounds the central function on a ball whose radius is proportional to
`exp (-(m+1) (L_j + 1))`. Cauchy bounds each requested jet by an affine function of `L_j`, which the inward buffer absorbs. -/
/-- Up to the leading node the raw jets of a re-evaluated weighted charge chart grow on whole bands below their sides.
Source: `08-mixed.tex:209–305,1138–1225`; `07-regular.tex:528–557`. -/
theorem MixedWeightedChart.centralRoomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (X.LabelCentral array) := by
  obtain ⟨C₀, ε₀, M, hC₀, hε₀, hM, hcentralBall⟩ := X.central_ball
  let ε : ℝ := min 1 ε₀
  have hε : 0 < ε := lt_min zero_lt_one hε₀
  have hεle : ε ≤ 1 := min_le_left _ _
  have hε₀' : ε ≤ ε₀ := min_le_right _ _
  let M₁ : ℝ := max 1 M
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁
  have hMle : M ≤ M₁ := le_max_right _ _
  let Rw := (X.plan array R').working
  let nmax : ℕ := Rw.derivatives.sup List.length
  obtain ⟨T₀, K₀, hT₀, hK₀, habsorb⟩ :=
    centralRoomGrowth_exists_log_absorb
      (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1)))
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
  intro i sign j α hl hc word' hword z hz admitted hready
  let T' := T.test i
  have hzRoom : z ∈ (T'.geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain (T'.geometry.room sign j) hz
  have hjlead : j ≤ X.lead := by
    unfold MixedWeightedChart.LabelCentral at hc
    rcases hc with hj0 | ⟨_, hj⟩
    · apply Fin.le_def.mpr
      simp [hj0]
    · exact hj
  classical
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hrawcentral :
      ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ = X.centralLifted := by
    change mixedRaw X.centralLifted (X.jet array).tree X.prefixRaw sign
      ⟨j.castSucc, α⟩ = X.centralLifted
    by_cases hj0 : j.val = 0
    · have hlabel0 : j.castSucc = 0 := by
        apply Fin.ext
        simp [hj0]
      rw [mixedRaw, if_pos hlabel0]
    · have hlabelne : j.castSucc ≠ 0 := by
        intro h
        exact hj0 (by simpa using congrArg Fin.val h)
      have hnotabs : ¬ labelAbsent
          (X.jet array).tree sign ⟨j.castSucc, α⟩ := by
        unfold MixedWeightedChart.LabelCentral at hc
        rcases hc with h0 | ⟨habs, _⟩
        · exact (hj0 h0).elim
        · exact habs
      have hnotterm : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
        intro h
        have hv : j.val = m := by simpa using congrArg Fin.val h
        omega
      have hleadval : j.val ≤ X.lead.val := Fin.le_def.mp hjlead
      simp [mixedRaw, hlabelne, hnotabs, hnotterm, MixedWeightedChart.prefixRaw, hleadval]
  have hseedDomain : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← (hE i).domain]
  obtain ⟨V, rRep, hVopen, hzV, htag, hrep⟩ :=
    centralRoomGrowth_locally_represented_of_eq hrawcentral
      ((seed i).raw sign ⟨j.castSucc, α⟩) z hseedDomain
  have hrepAt := hrep z ⟨hzV, hseedDomain⟩
  have hxcentral : x₀ ∈ X.centralDomain := by
    simpa only [MixedWeightedChart.centralLifted,
      ExactZeroCharts.holomorphicLiftedFunction, x₀] using hrepAt.1
  let rawValue : ComplexSpace (n + k) → ℂ :=
    X.centralLifted.value rRep
  have hvalue :
      X.centralLifted.value rRep = X.centralValue := by
    simpa only [MixedWeightedChart.centralLifted,
      ExactZeroCharts.holomorphicLiftedFunction]
  have hjetId : x₀ ∈ X.centralDomain ∧ ∀ word',
      ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' X.centralValue x₀ := by
    refine ⟨hxcentral, ?_⟩
    intro word'
    calc
      ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z =
          ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' z :=
            (hE i).raw_jet sign ⟨j.castSucc, α⟩ word' z hseedDomain
      _ = complexIndependentJet word'
          rawValue (T'.input z) := by simpa [rawValue] using hrepAt.2 word'
      _ = complexIndependentJet word' X.centralValue x₀ := by
        simp [rawValue, x₀, hvalue]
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
      simp
      )
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    exact h
  have hzU : U ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : T'.geometry.error.value z.re ≤ 1 := by
    exact (T.geometry_error_le_of_mem_room hzRoom).trans (hU z.re hzU).le
  have hLj : 1 < T'.path.referenceLog j z.re :=
    T'.geometry.reference_positive sign j j z.re hzRoom.1
  have hLnonneg : 0 ≤ T'.path.referenceLog j z.re := by linarith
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
  have hcentralOrd : complexOrdinaryPart x₀ ∈
      Metric.ball (fun q => (b q : ℂ)) X.radius := X.central_ordinary x₀ hxcentral
  have hcentralOrd4 : complexOrdinaryPart x₀ ∈
      Metric.ball (fun q => (b q : ℂ)) (4 * X.radius) := by
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_ball.mp hcentralOrd
    have hrad : X.radius ≤ 4 * X.radius := by nlinarith [X.radius_pos]
    exact lt_of_lt_of_le hdist hrad
  have hbaseOrd : complexOrdinaryPart x₀ ∈ X.baseData.ordinaryDomain :=
    X.ball_inside hcentralOrd4
  have hbaseOrd' := hbaseOrd
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hbaseOrd'
  have hbaseExt : complexOrdinaryPart x₀ ∈ X.baseExtension.domain := by
    exact hbaseOrd'.1.1.1
  have hx0ext : complexOrdinaryPart x₀ ∈ X.extension.domain := by
    change complexOrdinaryPart x₀ ∈ X.baseExtension.domain ∧
      complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius
    exact ⟨hbaseExt, hcentralOrd⟩
  have hOrdEq : complexOrdinaryPart (T'.input z) = T'.ordinary.value z := by
    funext q
    simp [PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hOrdDomain : T'.ordinary.value z ∈ X.extension.domain := by
    simpa [x₀, hOrdEq] using hx0ext
  have hOrdRoom : z ∈ T'.ordinary.domain :=
    (T'.room_ordinary_range hzRoom).1
  have hPre : z ∈ chartPreimage T' X.extension.domain := ⟨hOrdRoom, hOrdDomain⟩
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      X.extension.background (T'.ordinary.value z) l := by
    intro l
    have h0 := (E' i).background_identity sign j l z hzRoom
    have h1 := (hE i).background_jet sign j l [] z hPre
    have hOrdEq' : complexOrdinaryPart ((T.test i).input z) =
        (T.test i).ordinary.value z := by
      simpa [T'] using hOrdEq
    have h1' := h1
    simp only [complexIndependentJet] at h1'
    rw [hOrdEq'] at h1'
    calc
      (T'.geometry.determination sign j).background z l =
          ((E' i).background sign j l).jet [] z := h0.symm
      _ = X.extension.background (T'.ordinary.value z) l := h1'
  have hscales : ∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤
      Real.exp (T'.path.referenceLog j z.re + 1) := by
    intro l hjl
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
    have hscaleEq : flagScales X.baseExtension x₀ l =
        (T'.geometry.determination sign j).scale l z := by
      let Z : Fin m → ℂ := fun q => (T'.geometry.determination sign j).scale q z
      have hzDet := T'.geometry.domain_inside sign j hzRoom
      have hfree : ∀ q, Z (F.freeNode q) = complexFreePart x₀ q := by
        intro q
        dsimp [Z, BandDetermination.scale]
        rw [(T'.geometry.determination sign j).free_identity z hzDet q]
        simp [x₀, PacketTest.input, complexFreePart]
      have hdep : ∀ q, q ∉ Set.range F.freeNode →
          Z q = Complex.exp (∑ r, (F.coefficient q r : ℂ) * Z r +
            (X.baseExtension.background (T'.ordinary.value z)) q) := by
        intro q hfreeq
        have hbgBase : (T'.geometry.determination sign j).background z q =
            X.baseExtension.background (T'.ordinary.value z) q := by
          simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using hbg q
        dsimp [Z, BandDetermination.scale]
        rw [(T'.geometry.determination sign j).dependency_identity z hzDet q hfreeq,
          hbgBase]
      have hfix := centralRoomGrowth_flagScaleVector_eq_of_equations F
        (X.baseExtension.background (T'.ordinary.value z)) (complexFreePart x₀) Z hfree hdep
      change flagScaleVector F (X.baseExtension.background (complexOrdinaryPart x₀))
        (complexFreePart x₀) l = Z l
      have hord : complexOrdinaryPart x₀ = T'.ordinary.value z := by
        simpa [x₀] using hOrdEq
      rw [hord]
      exact congrFun hfix l
    rw [hscaleEq, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := T'.geometry.angular_real sign j l z hjl hzRoom
    have hlogupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
      have := (abs_le.mp hangular).2
      linarith
    have hgap' : T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by linarith
    have hscaleupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog j z.re + 1 := by
      linarith
    exact hscaleupper
  let W : ℝ := Real.exp (T'.path.referenceLog j z.re + 1)
  have hW : 1 ≤ W := by
    dsimp [W]
    have h' : Real.exp 0 ≤ Real.exp (T'.path.referenceLog j z.re + 1) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa using h'
  have hball := hcentralBall j hjlead W hW x₀ hxcentral (by simpa [W] using hscales)
  let r : ℝ := ε / (C₀ * W) ^ (m + 1)
  have hden : 0 < (C₀ * W) ^ (m + 1) := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ ε₀ / (C₀ * W) ^ (m + 1) := by
    dsimp [r]
    exact div_le_div_of_nonneg_right hε₀' hden.le
  have hana : AnalyticOnNhd ℂ X.centralValue (Metric.ball x₀ r) := by
    intro x hx
    exact hball.1 x (Metric.ball_subset_ball hrle hx)
  have hbnd : ∀ x ∈ Metric.ball x₀ r, ‖X.centralValue x‖ ≤ M₁ := by
    intro x hx
    exact (hball.2 x (Metric.ball_subset_ball hrle hx)).trans hMle
  let N : ℝ := word'.length
  let δ : ℝ := r / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN1 : 0 < N + 1 := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : word'.length ≤ Rw.derivatives.sup List.length := Finset.le_sup hword
    change (word'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hdelta_lt : N * δ < r := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one hN1).2 (by linarith)
    have hmultiply := mul_lt_mul_of_pos_left hfrac hr
    convert hmultiply using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using (sub_pos.mpr hdelta_lt)
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := X.centralValue) hana hbnd word' hδ (y := x₀) hcenter
  have hjet := hjetId.2 word'
  rw [hjet]
  have hjetbound : ‖complexIndependentJet word' X.centralValue x₀‖ ≤
      M₁ * ((N + 1) / r) ^ word'.length := by
    calc
      _ ≤ M₁ / δ ^ word'.length := hcauchy
      _ = M₁ * ((N + 1) / r) ^ word'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (N + 1) / r
  have hQ : 1 ≤ Q := by
    have hden1 : r ≤ 1 := by
      dsimp [r]
      have hpow : 1 ≤ (C₀ * W) ^ (m + 1) := by
        apply one_le_pow₀
        have hprod := mul_le_mul hC₀ hW (by norm_num) (by positivity)
        simpa using hprod
      exact (div_le_one hden).2 (by nlinarith [hεle, hpow])
    dsimp [Q]
    calc
      (1 : ℝ) ≤ N + 1 := by
        have hN : 0 ≤ N := by dsimp [N]; positivity
        linarith
      _ = (N + 1) / 1 := by ring
      _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hr hden1
  have hprod : 1 ≤ M₁ * Q ^ word'.length := by
    have hpow : 1 ≤ Q ^ word'.length := one_le_pow₀ hQ
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M₁ * Q ^ word'.length := mul_le_mul hM₁ hpow (by norm_num) (by positivity)
  have hmax : max 1 ‖complexIndependentJet word' X.centralValue x₀‖ ≤
      M₁ * Q ^ word'.length := max_le_iff.mpr ⟨hprod, hjetbound⟩
  have hlogjet : logPlusNorm (complexIndependentJet word' X.centralValue x₀) ≤
      Real.log M₁ + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul hM₁pos.ne' (by positivity), Real.log_pow] at hlog
    simpa [Q, N] using hlog
  have hlogQ : Real.log Q = Real.log (N + 1) - Real.log ε +
      ((m : ℝ) + 1) * (Real.log C₀ + T'.path.referenceLog j z.re + 1) := by
    dsimp [Q, r, W]
    rw [Real.log_div (by positivity) hr.ne']
    rw [Real.log_div hε.ne' (by positivity), Real.log_pow,
      Real.log_mul (lt_of_lt_of_le zero_lt_one hC₀).ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hKterm : 0 ≤ -Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1) := by
    have hepslog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hεle
    have hC0log : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
    have hC1 : 0 ≤ Real.log C₀ + 1 := by linarith
    have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + 1) := mul_nonneg hm1 hC1
    linarith
  have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (nmax : ℝ) := Nat.cast_nonneg _
    linarith
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hNlogsmall : 0 ≤ Real.log (N + 1) := by
    apply Real.log_nonneg
    linarith [hNnonneg]
  have hlogbound : logPlusNorm (complexIndependentJet word' X.centralValue x₀) ≤
      (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
        ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re := by
    rw [hlogQ] at hlogjet
    have hterm1 : N * Real.log (N + 1) ≤
        (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall
        (by positivity)
    have hterm2 : N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1)) ≤
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1)) :=
      mul_le_mul hNle le_rfl hKterm (by positivity)
    have hterm3 : N * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) ≤
        (nmax : ℝ) * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) :=
      mul_le_mul_of_nonneg_right hNle (by positivity)
    have hsplit : N * (Real.log (N + 1) - Real.log ε + ((m : ℝ) + 1) *
          (Real.log C₀ + T'.path.referenceLog j z.re + 1)) =
        N * Real.log (N + 1) +
          N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1)) +
          N * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) := by ring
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
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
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
    rw [hjetId.2 word']
    calc
      _ ≤ (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
          (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
            ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re := hlogbound
      _ ≤ K₀ * (Real.exp (T'.path.referenceLog j z.re) /
          (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1))) :=
        hlogAbs
      _ ≤ K₀ * ((T'.geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hbuffer hK₀
  rw [← hjet]
  exact hfinal

end Hilbert16.MixedLayers
