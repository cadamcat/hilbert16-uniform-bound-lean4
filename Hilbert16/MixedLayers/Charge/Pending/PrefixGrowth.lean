import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityCentralJetEq
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityPrefixJetEq
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.Retest.PrefixSupport
/-!
# Raw growth of the prefix labels of a charge chart after the leading node
-/

noncomputable section

set_option maxHeartbeats 400000

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The logarithm constant attached to one charge label by `prefix_ball`: for the label's own
band and prefix, the flat part of the Cauchy bound of its extraction, computed from the
constants of the ball estimate. Labels outside the scope of `prefix_ball` carry the value `0`. -/
private def mixedPrefixLogConst {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed S C) D} (X : MixedChargeChart G c₀ word A) (nmax : ℕ)
    (p : (j : Fin m) × Space j.val) : ℝ :=
  if hlead : (mixedLeadNode A).val < p.1.val then
    if hν : 0 ≤ mixedLeadCharge A p.2 then
      let h := X.prefix_ball p.1 p.2 hlead hν
      let C₀ := Classical.choose h
      let ε₀ := Classical.choose (Classical.choose_spec h)
      let M := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      Real.log (max 1 M) + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log (min ε₀ 1) + ((m : ℝ) + 1) * (Real.log C₀ + 1))
    else 0
  else 0

/-- The exponential rate attached to one charge label by `prefix_ball`. -/
private def mixedPrefixChargeConst {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed S C) D} (X : MixedChargeChart G c₀ word A)
    (p : (j : Fin m) × Space j.val) : ℝ :=
  if hlead : (mixedLeadNode A).val < p.1.val then
    if hν : 0 ≤ mixedLeadCharge A p.2 then
      let h := X.prefix_ball p.1 p.2 hlead hν
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h)))
    else 0
  else 0

/-- Two solutions of the triangular scale recurrence with the same free part agree when they
have the same background: the value at a dependent node is determined by the values at the
strictly later nodes. -/
private theorem mixedPrefix_flagScaleVector_eq_of_equations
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

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/- Proof sketch. As `layer_prefixLateRoomGrowth_of_ball` (OneRateLayers/Pending/PrefixLateRoomGrowth.lean) with
`X.prefix_ball` in place of `layerPrefixLate_ball`. For each requested label `(sign, ⟨j.castSucc,
α⟩)` with `X.LabelPrefix array` (finitely many: `(requestedMainLabels Rw)` is finite, `Rw := (X.plan array R').working`; take maxima)
and `0 ≤ mixedLeadCharge A α`, `X.prefix_ball j α hl hν` (`hl : lead < j` from the label class) gives `C₀ ε₀ M c`.
At `z ∈ belowSide` of room `j` of test `i`, ready, `x₀ := (T.test i).input z`: (1) `X.prefix_jet_eq array (hE i) hl
hp hz.1` (Charge/Pending/JetIdentity.lean): for a negative charge the jets vanish and `logPlusNorm 0 = 0 ≤ K₀ * Re
(scale j z)` (`0 < Re scale j z` from `retained_buffer`); for a nonnegative charge `x₀ ∈ (X.rawPres _
hν).extractDomain j.val` and the jet is `complexIndependentJet word' f x₀` with `f := (X.rawPres _ hν).extract
j.val _ α`. (2)–(5) as in the layer sketch: scales from `chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i)` and
`flagScales_input_eq_scale X.extension`; `‖scale l z‖ ≤ W := Real.exp (L_j u + 1)` and `|Re scale l z| ≤ s := Re (scale
j z)` for `j ≤ l` (`inward_buffer`, `2 ≤ sideWeight` from `X.sideWeight`); `X.prefix_ball` at `(W, s, x₀)`; Cauchy
with `δ := r / (Nw + 1)`; `exists_log_absorb`. -/
/-- After the leading node the raw jets of a re-evaluated charge chart grow on
whole bands below their sides: each charge extraction is a finite sum of Taylor
coefficients of the charge value, bounded on fixed polydisks of the room, times shift
monomials of modulus `exp (C Re Z_j)` below the side; Cauchy estimates on balls of radius
`exp (-C (Re Z_j + L_j))`. Source: `08-mixed.tex:438–517,1138–1225`. -/
theorem MixedChargeChart.prefixRoomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (X.LabelPrefix array) := by
  classical
  let Rw := (X.plan array R').working
  let nmax : ℕ := Rw.derivatives.sup List.length
  let toPair : (Bool × PacketLabel m) → ((j : Fin m) × Space j.val) := fun l =>
    if h : l.2.1.val < m then ⟨⟨l.2.1.val, h⟩, l.2.2⟩
    else ⟨⟨0, X.nodes_pos⟩, fun i => i.elim0⟩
  let Pairs : Finset ((j : Fin m) × Space j.val) := (requestedMainLabels Rw).image toPair
  let Aval : ℝ :=
    (insert 0 (Pairs.image (fun p => mixedPrefixLogConst X nmax p))).max'
      (Finset.insert_nonempty _ _)
  let cmax : ℝ :=
    (insert 0 (Pairs.image (fun p => mixedPrefixChargeConst X p))).max'
      (Finset.insert_nonempty _ _)
  have hAval0 : 0 ≤ Aval := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hcmax0 : 0 ≤ cmax := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  obtain ⟨T₀, K', hT₀, hK'0, habsorb⟩ :=
    exists_log_absorb Aval ((nmax : ℝ) * ((m : ℝ) + 1)) T.commonBound T.commonBound_positive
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
  let K₀ : ℝ := K' + cmax + (nmax : ℝ) * cmax
  have hK₀0 : 0 ≤ K₀ := by
    have h1 : 0 ≤ (nmax : ℝ) * cmax := mul_nonneg (Nat.cast_nonneg _) hcmax0
    dsimp only [K₀]
    linarith
  refine ⟨K₀, H₀, hK₀0, hH₀, ?_⟩
  intro i sign j α hl hp word' hword z hz admitted hready
  let T' := T.test i
  have hzRoom : z ∈ (T'.geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain (T'.geometry.room sign j) hz
  obtain ⟨hj0, hnotabs, hlead⟩ := hp
  have hpl : X.LabelPrefix array sign j α := ⟨hj0, hnotabs, hlead⟩
  -- the label's pair lies in the finite set used for the maxima
  have hpairs : (⟨j, α⟩ : (j : Fin m) × Space j.val) ∈ Pairs := by
    refine Finset.mem_image.mpr ⟨(sign, (⟨j.castSucc, α⟩ : PacketLabel m)), mem_requestedMainLabels.mpr hl, ?_⟩
    simp only [toPair]
    rw [dif_pos (show (j.castSucc : Fin (m + 1)).val < m from j.isLt)]
    rfl
  -- the scale below the side is positive
  have hscale_pos : 0 < ((T'.geometry.determination sign j).scale j z).re := by
    have hret := T'.geometry.retained_buffer sign j j z le_rfl hzRoom
    have hlog := T'.geometry.reference_positive sign j j z.re hzRoom.1
    have hleft : 0 < T'.path.scale j z.re / (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
      div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    exact lt_of_lt_of_le hleft hret
  by_cases hν : 0 ≤ mixedLeadCharge A α
  · -- nonnegative charge: the extraction is holomorphic and bounded on the Cauchy ball
    let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
    let L : ℝ := T'.path.referenceLog j z.re
    obtain ⟨hxdom, hjet⟩ := (X.prefix_jet_eq array (hE i) hpl admitted).1 hν
    -- constants of the label's ball estimate
    let hpb := X.prefix_ball j α hlead hν
    let C₀ : ℝ := Classical.choose hpb
    let ε₀ : ℝ := Classical.choose (Classical.choose_spec hpb)
    let M : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec hpb))
    let c : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hpb)))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hpb)))
    obtain ⟨hC₀, hε₀, hM, hc, hball⟩ := hspec
    let ε' : ℝ := min ε₀ 1
    have hε'pos : 0 < ε' := lt_min hε₀ zero_lt_one
    have hε'1 : ε' ≤ 1 := min_le_right _ _
    have hε'le : ε' ≤ ε₀ := min_le_left _ _
    let Alog : ℝ := Real.log (max 1 M) + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
      (nmax : ℝ) * (-Real.log ε' + ((m : ℝ) + 1) * (Real.log C₀ + 1))
    have hA : Alog ≤ Aval := by
      have hle : mixedPrefixLogConst X nmax ⟨j, α⟩ ≤ Aval :=
        Finset.le_max' _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpairs))
      have heq : mixedPrefixLogConst X nmax ⟨j, α⟩ = Alog := by
        simp only [mixedPrefixLogConst, dif_pos hlead, dif_pos hν]
        rfl
      rwa [heq] at hle
    have hc_le : c ≤ cmax := by
      have hle : mixedPrefixChargeConst X ⟨j, α⟩ ≤ cmax :=
        Finset.le_max' _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpairs))
      have heq : mixedPrefixChargeConst X ⟨j, α⟩ = c := by
        simp only [mixedPrefixChargeConst, dif_pos hlead, dif_pos hν]
        rfl
      rwa [heq] at hle
    -- the ordinary part of the input lies in the chart
    have hOrdEq : complexOrdinaryPart (T'.input z) = T'.ordinary.value z := by
      funext q
      simp [PacketTest.input, complexOrdinaryPart, Fin.append_left]
    have hbaseOrd : complexOrdinaryPart (T'.input z) ∈ X.baseData.ordinaryDomain := by
      have h1 := hxdom.1
      simp only [MixedChargeChart.rawPres, FlagPresentation.restrictBall,
        X.pres_ordinary (mixedLeadCharge A α) hν] at h1
      exact h1.1
    have hbaseOrd' := hbaseOrd
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hbaseOrd'
    have hbaseExt : complexOrdinaryPart (T'.input z) ∈ X.baseExtension.domain := hbaseOrd'.1.1.1
    have hx0ext : complexOrdinaryPart (T'.input z) ∈ X.extension.domain := by
      have h1 := hxdom.1
      rw [MixedChargeChart.rawPres, FlagPresentation.restrictBall] at h1
      exact ⟨hbaseExt, h1.2⟩
    have hOrdDomain : T'.ordinary.value z ∈ X.extension.domain := by
      simpa [hOrdEq] using hx0ext
    have hOrdRoom : z ∈ T'.ordinary.domain :=
      (T'.room_ordinary_range hzRoom).1
    have hPre : z ∈ chartPreimage T' X.extension.domain := ⟨hOrdRoom, hOrdDomain⟩
    -- the band background agrees with the chart background
    have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
        X.extension.background (T'.ordinary.value z) l := by
      intro l
      have h0 := (E' i).background_identity sign j l z hzRoom
      have h1 := (hE i).background_jet sign j l [] z hPre
      have h1' := h1
      simp only [complexIndependentJet] at h1'
      rw [hOrdEq] at h1'
      calc
        (T'.geometry.determination sign j).background z l =
            ((E' i).background sign j l).jet [] z := h0.symm
        _ = X.extension.background (T'.ordinary.value z) l := h1'
    -- the chart scales are the band scales at the test input
    have hscaleEq : ∀ l, flagScales X.baseExtension (T'.input z) l =
        (T'.geometry.determination sign j).scale l z := by
      intro l
      let Z : Fin m → ℂ := fun q => (T'.geometry.determination sign j).scale q z
      have hzDet := T'.geometry.domain_inside sign j hzRoom
      have hfree : ∀ q, Z (F.freeNode q) = complexFreePart (T'.input z) q := by
        intro q
        dsimp [Z, BandDetermination.scale]
        rw [(T'.geometry.determination sign j).free_identity z hzDet q]
        simp [PacketTest.input, complexFreePart]
      have hdep : ∀ q, q ∉ Set.range F.freeNode →
          Z q = Complex.exp (∑ r, (F.coefficient q r : ℂ) * Z r +
            (X.baseExtension.background (T'.ordinary.value z)) q) := by
        intro q hfreeq
        have hbgBase : (T'.geometry.determination sign j).background z q =
            X.baseExtension.background (T'.ordinary.value z) q := by
          simpa [MixedChargeChart.extension, FlagChartExtension.restrict] using hbg q
        dsimp [Z, BandDetermination.scale]
        rw [(T'.geometry.determination sign j).dependency_identity z hzDet q hfreeq, hbgBase]
      have hfix := mixedPrefix_flagScaleVector_eq_of_equations F
        (X.baseExtension.background (T'.ordinary.value z)) (complexFreePart (T'.input z)) Z hfree hdep
      change flagScaleVector F (X.baseExtension.background (complexOrdinaryPart (T'.input z)))
        (complexFreePart (T'.input z)) l = Z l
      have hord : complexOrdinaryPart (T'.input z) = T'.ordinary.value z := hOrdEq
      rw [hord]
      exact congrFun hfix l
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
    have herr : T'.geometry.error.value z.re ≤ 1 :=
      (T.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hzRoom)).trans (hU z.re hzU).le
    have hLj : 1 < L :=
      T'.geometry.reference_positive sign j j z.re hzRoom.1
    have hLnonneg : 0 ≤ L := by linarith
    have hLjready : T₀ ≤ L := by
      have h := hready (.logarithm j, T₀) (by
        change (.logarithm j, T₀) ∈
          (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
            (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
            [(.logarithm last, Real.exp U)]
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      change T₀ ≤ L at h
      exact h
    -- modulus bound of the scales from band `j` on
    have hscales : ∀ l, j ≤ l → ‖(T'.geometry.determination sign j).scale l z‖ ≤
        Real.exp (L + 1) := by
      intro l hjl
      have hgap : 0 ≤ L - T'.path.referenceLog l z.re := by
        by_cases heq : j = l
        · subst heq
          linarith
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
          change max e.2 0 ≤ L +
            (-1) * T'.path.referenceLog l z.re at h
          have hzero : 0 ≤ max e.2 0 := le_max_right _ _
          linarith
      rw [BandDetermination.scale, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hangular := T'.geometry.angular_real sign j l z hjl hzRoom
      have hlogupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
          T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
        have := (abs_le.mp hangular).2
        linarith
      have hgap' : T'.path.referenceLog l z.re ≤ L := by linarith
      linarith
    -- real part bound of the scales from band `j` on
    have hsabs : ∀ l, j ≤ l →
        |((T'.geometry.determination sign j).scale l z).re| ≤
          s := by
      intro l hjl
      have hpos : 0 < ((T'.geometry.determination sign j).scale l z).re := by
        have hret := T'.geometry.retained_buffer sign j l z hjl hzRoom
        have hlog := T'.geometry.reference_positive sign j l z.re hzRoom.1
        have hleft : 0 < T'.path.scale l z.re /
            (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
          div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
        exact lt_of_lt_of_le hleft hret
      have hle : ((T'.geometry.determination sign j).scale l z).re ≤
          s := by
        by_cases heq : j = l
        · subst heq
          exact le_rfl
        · have hltval : j.val < l.val := by
            have hleval := Fin.le_def.mp hjl
            have hneval : j.val ≠ l.val := fun h => heq (Fin.ext h)
            omega
          have hlt : j < l := Fin.lt_def.mpr hltval
          have hnonneg : ∀ q ∈ Finset.univ.filter (j < ·),
              0 ≤ ((T'.geometry.determination sign j).scale q z).re := by
            intro q hq
            have hqlt : j < q := (Finset.mem_filter.mp hq).2
            have hret := T'.geometry.retained_buffer sign j q z (le_of_lt hqlt) hzRoom
            have hlog := T'.geometry.reference_positive sign j q z.re hzRoom.1
            have hleft : 0 < T'.path.scale q z.re /
                (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
              div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
            exact (lt_of_lt_of_le hleft hret).le
          have hmem : l ∈ Finset.univ.filter (j < ·) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩
          have hsingle : ((T'.geometry.determination sign j).scale l z).re ≤
              ∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re :=
            Finset.single_le_sum (f := fun q => ((T'.geometry.determination sign j).scale q z).re)
              hnonneg hmem
          have hsum0 : 0 ≤ ∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re :=
            Finset.sum_nonneg hnonneg
          have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
          have hsideW : 1 ≤ T'.geometry.sideWeight := by
            have := T'.geometry.sideWeight_large
            linarith
          have hprod : (∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re) ≤
              T'.geometry.sideWeight * (∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re) :=
            le_mul_of_one_le_left hsum0 hsideW
          have hbuf : 0 ≤ T'.path.scale j z.re /
              (T'.geometry.constant * Real.rpow (L)
                (T'.geometry.sidePower + 1)) := by
            have h1 : 0 < T'.path.scale j z.re := Real.exp_pos _
            have h2 : 0 < Real.rpow (L)
                (T'.geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
            have h3 : 0 < T'.geometry.constant * Real.rpow (L)
                (T'.geometry.sidePower + 1) := mul_pos T'.geometry.constant_positive h2
            exact (div_pos h1 h3).le
          calc ((T'.geometry.determination sign j).scale l z).re
              ≤ ∑ q ∈ Finset.univ.filter (j < ·),
                  ((T'.geometry.determination sign j).scale q z).re := hsingle
            _ ≤ T'.geometry.sideWeight * (∑ q ∈ Finset.univ.filter (j < ·),
                  ((T'.geometry.determination sign j).scale q z).re) := hprod
            _ ≤ s := by linarith
      rw [abs_of_pos hpos]
      exact hle
    -- the ball estimate at the test input
    let W : ℝ := Real.exp (L + 1)
    have hW : 1 ≤ W := by
      dsimp [W]
      have h' : Real.exp 0 ≤ Real.exp (L + 1) :=
        Real.exp_le_exp.mpr (by linarith)
      simpa using h'
    have hscales' : ∀ l, j ≤ l → ‖flagScales X.baseExtension (T'.input z) l‖ ≤ W := by
      intro l hjl
      rw [hscaleEq l]
      exact hscales l hjl
    have hsabs' : ∀ l, j ≤ l → |(flagScales X.baseExtension (T'.input z) l).re| ≤
        s := by
      intro l hjl
      rw [hscaleEq l]
      exact hsabs l hjl
    have hball' := hball W s hW hscale_pos.le
      (T'.input z) hxdom hscales' hsabs'
    let r : ℝ := ε' * Real.exp (-(c * s)) /
      (C₀ * W) ^ (m + 1)
    have hrpos : 0 < r := by
      have h1 : 0 < Real.exp (-(c * s)) :=
        Real.exp_pos _
      have h2 : 0 < (C₀ * W) ^ (m + 1) := by
        have : 0 < C₀ * W := by
          have := hC₀
          have := hW
          positivity
        exact pow_pos this _
      dsimp [r]
      positivity
    -- the extraction is holomorphic and bounded on the smaller ball
    let f : ComplexSpace (n + k) → ℂ :=
      (X.rawPres (mixedLeadCharge A α) hν).extract j.val j.isLt.le α
    have hrle : r ≤ ε₀ * Real.exp (-(c * s)) /
        (C₀ * W) ^ (m + 1) := by
      dsimp [r]
      gcongr
    have hana : AnalyticOnNhd ℂ f (Metric.ball (T'.input z) r) := by
      intro x hx
      exact hball'.1 x (Metric.ball_subset_ball hrle hx)
    have hbnd : ∀ x ∈ Metric.ball (T'.input z) r,
        ‖f x‖ ≤ M * Real.exp (c * s) := by
      intro x hx
      exact hball'.2 x (Metric.ball_subset_ball hrle hx)
    let N : ℝ := word'.length
    let δ : ℝ := r / (N + 1)
    have hN0 : 0 ≤ N := by dsimp [N]; positivity
    have hN1 : 0 < N + 1 := by linarith
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hNle : N ≤ (nmax : ℝ) := by
      have hwordle : word'.length ≤ Rw.derivatives.sup List.length := Finset.le_sup hword
      change (word'.length : ℝ) ≤ (nmax : ℝ)
      exact_mod_cast hwordle
    have hdelta_lt : N * δ < r := by
      dsimp [δ]
      have hfrac : N / (N + 1) < 1 := (div_lt_one hN1).2 (by linarith)
      have hmultiply := mul_lt_mul_of_pos_left hfrac hrpos
      convert hmultiply using 1 <;> ring
    have hcenter : T'.input z ∈ Metric.ball (T'.input z) (r - N * δ) := by
      apply Metric.mem_ball.mpr
      simpa [dist_self] using (sub_pos.mpr hdelta_lt)
    have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
      (f := f) hana hbnd word' hδ (y := T'.input z) hcenter
    have hjet := hjet word'
    rw [hjet]
    have hjetbound : ‖complexIndependentJet word' f (T'.input z)‖ ≤
        M * Real.exp (c * s) *
          ((N + 1) / r) ^ word'.length := by
      calc
        _ ≤ (M * Real.exp (c * s)) /
            δ ^ word'.length := hcauchy
        _ = M * Real.exp (c * s) *
            ((N + 1) / r) ^ word'.length := by
          dsimp [δ]
          rw [div_eq_mul_inv, ← inv_pow, inv_div]
    let Q : ℝ := (N + 1) / r
    have hr1 : r ≤ 1 := by
      have hexp1 : Real.exp (-(c * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ c * s :=
          mul_nonneg hc hscale_pos.le
        linarith
      have hnum : ε' * Real.exp (-(c * s)) ≤ 1 := by
        nlinarith [hε'1, hexp1, hε'pos, Real.exp_pos (-(c * s))]
      have hden : 1 ≤ (C₀ * W) ^ (m + 1) := by
        apply one_le_pow₀
        have h1 : 1 ≤ C₀ * W := by
          have := hW
          have := hC₀
          nlinarith
        exact h1
      have hdenpos : 0 < (C₀ * W) ^ (m + 1) := lt_of_lt_of_le zero_lt_one hden
      have hform : r = ε' * Real.exp (-(c * s)) /
          (C₀ * W) ^ (m + 1) := rfl
      rw [hform]
      exact (div_le_one hdenpos).2 (by linarith)
    have hQ : 1 ≤ Q := by
      dsimp [Q]
      rw [one_le_div hrpos]
      linarith
    have hBig1 : 1 ≤ max 1 M * Real.exp (c * s) *
        Q ^ word'.length := by
      have h1 : (1 : ℝ) ≤ max 1 M := le_max_left _ _
      have h2 : (1 : ℝ) ≤ Real.exp (c * s) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg hc hscale_pos.le
      have h3 : (1 : ℝ) ≤ Q ^ word'.length := one_le_pow₀ hQ
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ max 1 M * Real.exp (c * s) *
            Q ^ word'.length := by gcongr
    have hmax_le : max 1 ‖complexIndependentJet word' f (T'.input z)‖ ≤
        max 1 M * Real.exp (c * s) *
          Q ^ word'.length := by
      refine max_le hBig1 ?_
      calc
        ‖complexIndependentJet word' f (T'.input z)‖ ≤
            M * Real.exp (c * s) *
              Q ^ word'.length := hjetbound
        _ ≤ max 1 M * Real.exp (c * s) *
              Q ^ word'.length := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact le_max_right 1 M
    have hlog_jet : logPlusNorm (complexIndependentJet word' f (T'.input z)) ≤
        Real.log (max 1 M * Real.exp (c * s) *
          Q ^ word'.length) := by
      unfold logPlusNorm
      exact Real.log_le_log (by positivity) hmax_le
    have hBigpos : 0 < max 1 M * Real.exp (c * s) *
        Q ^ word'.length := lt_of_lt_of_le zero_lt_one hBig1
    have hlog_eq : Real.log (max 1 M * Real.exp (c * s) *
          Q ^ word'.length) =
        Real.log (max 1 M) + c * s +
          N * Real.log Q := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    have hlogQ : Real.log Q = Real.log (N + 1) - Real.log ε' +
        c * s +
          ((m : ℝ) + 1) * (Real.log C₀ + Real.log W) := by
      have hC0W : 0 < C₀ * W :=
        mul_pos (lt_of_lt_of_le zero_lt_one hC₀) (lt_of_lt_of_le zero_lt_one hW)
      have hexp : 0 < Real.exp (-(c * s)) :=
        Real.exp_pos _
      have hform : r = ε' * Real.exp (-(c * s)) /
          (C₀ * W) ^ (m + 1) := rfl
      dsimp [Q]
      rw [hform, Real.log_div (by positivity) hrpos.ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hε'pos) (ne_of_gt hexp), Real.log_exp, Real.log_pow,
        Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hC₀))
          (ne_of_gt (lt_of_lt_of_le zero_lt_one hW))]
      push_cast
      ring
    have hlogW : Real.log W = L + 1 := Real.log_exp _
    have hlogbound : logPlusNorm (complexIndependentJet word' f (T'.input z)) ≤
        Alog + (c + (nmax : ℝ) * c) * s +
          ((nmax : ℝ) * ((m : ℝ) + 1)) * L := by
      have h1 := hlog_jet
      rw [hlog_eq] at h1
      rw [hlogQ] at h1
      rw [hlogW] at h1
      have hlogN0 : 0 ≤ Real.log (N + 1) :=
        Real.log_nonneg (by linarith)
      have hlogNle : Real.log (N + 1) ≤ Real.log ((nmax : ℝ) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hnegeps : 0 ≤ -Real.log ε' := by
        have h := Real.log_nonpos hε'pos.le hε'1
        linarith
      have hC0log : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
      have hmn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hT1 : N * Real.log (N + 1) ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
        mul_le_mul hNle hlogNle hlogN0 (Nat.cast_nonneg _)
      have hT2 : N * (-Real.log ε') ≤ (nmax : ℝ) * (-Real.log ε') :=
        mul_le_mul_of_nonneg_right hNle hnegeps
      have hT3 : N * (c * s) ≤
          (nmax : ℝ) * (c * s) :=
        mul_le_mul_of_nonneg_right hNle (mul_nonneg hc hscale_pos.le)
      have hT4 : N * (((m : ℝ) + 1) * (Real.log C₀ + 1)) ≤
          (nmax : ℝ) * (((m : ℝ) + 1) * (Real.log C₀ + 1)) :=
        mul_le_mul_of_nonneg_right hNle (by positivity)
      have hT5 : N * (((m : ℝ) + 1) * L) ≤
          (nmax : ℝ) * (((m : ℝ) + 1) * L) :=
        mul_le_mul_of_nonneg_right hNle (mul_nonneg (by positivity) hLnonneg)
      have hsplit : N * (Real.log (N + 1) - Real.log ε' +
            c * s +
              ((m : ℝ) + 1) * (Real.log C₀ + (L + 1))) =
          N * Real.log (N + 1) + N * (-Real.log ε') +
            N * (c * s) +
              N * (((m : ℝ) + 1) * (Real.log C₀ + 1)) +
                N * (((m : ℝ) + 1) * L) := by
        ring
      rw [hsplit] at h1
      have hexpand : Alog + (c + (nmax : ℝ) * c) * s +
            ((nmax : ℝ) * ((m : ℝ) + 1)) * L =
          Real.log (max 1 M) + c * s +
            ((nmax : ℝ) * Real.log ((nmax : ℝ) + 1) + (nmax : ℝ) * (-Real.log ε') +
              (nmax : ℝ) * (((m : ℝ) + 1) * (Real.log C₀ + 1))) +
            (nmax : ℝ) * (c * s) +
              (nmax : ℝ) * (((m : ℝ) + 1) * L) := by
        dsimp [Alog]
        ring
      rw [hexpand]
      linarith
    have hbuffer : Real.exp (L) /
        (T.commonBound * Real.rpow (L)
          (T'.geometry.sidePower + 1)) ≤
          s := by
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
      have hpow : 0 < Real.rpow (L)
          (T'.geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
      have hdenOld : 0 < T'.geometry.constant *
          Real.rpow (L) (T'.geometry.sidePower + 1) :=
        mul_pos T'.geometry.constant_positive hpow
      have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
      have hfrac : Real.exp (L) /
          (T.commonBound * Real.rpow (L)
            (T'.geometry.sidePower + 1)) ≤
          Real.exp (L) /
            (T'.geometry.constant * Real.rpow (L)
              (T'.geometry.sidePower + 1)) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
      have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
      have hleft : 0 ≤ T'.geometry.sideWeight *
          ∑ l ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale l z).re :=
        mul_nonneg T'.geometry.sideWeight_positive.le hsum
      have hpartial : Real.exp (L) /
          (T'.geometry.constant * Real.rpow (L)
            (T'.geometry.sidePower + 1)) ≤
          s := by
        calc
          _ ≤ T'.geometry.sideWeight *
              ∑ l ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale l z).re +
                Real.exp (L) /
                  (T'.geometry.constant * Real.rpow (L)
                    (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
          _ ≤ s := hinward
      exact hfrac.trans hpartial
    have hlogAbs : Alog + ((nmax : ℝ) * ((m : ℝ) + 1)) * L ≤
        K' * (Real.exp (L) /
          (T.commonBound * Real.rpow (L)
            (T'.geometry.sidePower + 1))) := by
      have h := habsorb (L)
        (Real.exp (L) /
          (T.commonBound * Real.rpow (L)
            (T'.geometry.sidePower + 1))) T'.geometry.sidePower
        hLjready T'.geometry.sidePower_upper le_rfl
      refine le_trans ?_ h
      exact add_le_add_left hA _
    have hfinal : logPlusNorm (complexIndependentJet word' f (T'.input z)) ≤
        K₀ * s := by
      calc
        logPlusNorm (complexIndependentJet word' f (T'.input z)) ≤
            Alog + (c + (nmax : ℝ) * c) * s +
              ((nmax : ℝ) * ((m : ℝ) + 1)) * L := hlogbound
        _ ≤ (c + (nmax : ℝ) * c) * s +
              K' * (Real.exp (L) /
                (T.commonBound * Real.rpow (L)
                  (T'.geometry.sidePower + 1))) := by linarith [hlogAbs]
        _ ≤ (c + (nmax : ℝ) * c) * s +
              K' * s := by
          have h1 := mul_le_mul_of_nonneg_left hbuffer hK'0
          linarith
        _ ≤ (cmax + (nmax : ℝ) * cmax) * s + K' * s := by
          have hcm : c + (nmax : ℝ) * c ≤ cmax + (nmax : ℝ) * cmax := by
            have h2 := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg (α := ℝ) nmax)
            linarith
          have h3 := mul_le_mul_of_nonneg_right hcm hscale_pos.le
          linarith
        _ = K₀ * s := by
          dsimp only [K₀]
          ring
    exact hfinal
  · -- negative charge: the raw functions vanish
    have hzero := (X.prefix_jet_eq array (hE i) hpl admitted).2 hν
    rw [hzero word']
    have : logPlusNorm (0 : ℂ) = 0 := by simp [logPlusNorm]
    rw [this]
    exact mul_nonneg hK₀0 hscale_pos.le

end Hilbert16.MixedLayers
