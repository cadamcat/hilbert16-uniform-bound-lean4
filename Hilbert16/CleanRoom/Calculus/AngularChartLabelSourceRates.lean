import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRawBoundsPrecision
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
/-! # Label rates in differentiated chart bounds

The main raw sources keep the rates of their chosen decompositions.
The ordinary background sources retain the chart's common rate. The
same bounds still give the original transitions and safe columns.
Source: 03-separation.tex:91–112,142–205; 04-calculus.tex:90–158,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

open private ChartGoodSource ChartGoodSource.mk ChartGoodSource.count_le ChartGoodSource.precision
  ChartGoodSource.prefactor ChartGoodSource.cost_lower ChartGoodSource.no_join ChartGoodSource.numerical
  ChartNumericalSourceFacts.mk ChartNumericalSourceFacts.cost_large ChartNumericalSourceFacts.raw_loss
  ChartNumericalSourceFacts.rule_loss ChartNumericalSourceFacts.normalization_loss ChartNumericalSourceFacts.scale_loss
  chartGoodSource_exists chartUniformBoundsOfRawBounds
  chartBackgroundLog_nonneg one_le_chartBackgroundLog
  chartBackgroundRawJet_norm_le chartLogPlusNorm_bound
  chartBackgroundJet_norm_le chartBackgroundTruncation_terms_zero chartBackgroundTransitionFormulaEvaluation
  chartRoom_subset_preimage chartSnocZero chartBackgroundLabelTruncation chartBackgroundLabelTransitionFormulaEvaluation
  chartSafeColumn chartRawDomain from Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Main sources read the rate of their actual label. Other sources use the common floor. -/
def chartAtomRate {Tag : Type} {core : PacketCore Tag F n b}
    (common : ℝ) (rate : Bool × PacketLabel m → ℝ) : PacketAtom core → ℝ
  | .raw sign α => rate (sign, α)
  | _ => common

private theorem chartGoodSource_with_labelRates {J : FlagRawJet A word array E} {hm : 0 < m}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) (B : RawPacketBounds T E') (M : ℝ)
    (rate : Bool × PacketLabel m → ℝ)
    (measured : ∀ i sign j α hα word hw direction q,
      let src := (B.sources i sign j α hα word hw direction).source q
      rate (sign, ⟨j.castSucc, α⟩) ≤ src.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ src.costLower)
    (H : RateThreshold m) (equal : H = B.threshold)
    (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (J.toCore hm))
    (ha : RequestedSourceObject R sign j a)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R.derivatives)
    (d : DefectDirection (n + k)) :
    ∃ src : SourceDecomposition (E' i) sign j a w d H,
      ChartGoodSource B M H i sign j a w d src ∧
      ∀ q, chartAtomRate B.sourcePrecision rate a ≤ (src.source q).precision ∧
        chartAtomRate B.sourcePrecision rate a ≤ (src.source q).costLower := by
  subst H
  by_cases main : ∃ α, a = PacketAtom.raw sign ⟨j.castSucc, α⟩
  · obtain ⟨α, rfl⟩ := main
    have hlab : R.RequestedMainLabel sign ⟨j.castSucc, α⟩ := by
      rcases ha with ⟨β, same, req⟩ | ⟨l, same⟩ | ⟨l, β, same, _⟩
      · cases same
        exact req
      · cases same
      · cases same
    let src := B.sources i sign j α hlab w hw d
    refine ⟨src, ?_, measured i sign j α hlab w hw d⟩
    refine ChartGoodSource.mk (B.source_count i sign j α hlab w hw d)
      (B.source_precision i sign j α hlab w hw d)
      ?_ (B.source_cost_lower i sign j α hlab w hw d)
      (B.source_cutoff i sign j α hlab w hw d) ?_
    · intro q
      exact (B.source_prefactor i sign j α hlab w hw d q).trans
        (le_add_of_nonneg_right (chartBackgroundLog_nonneg M))
    · intro epsilon c H hn
      exact ChartNumericalSourceFacts.mk
        (hn.raw_loss i sign j α hlab w hw d) (hn.rule_loss i sign j α hlab w hw d)
        (hn.normalization_loss i sign j α hlab w hw d) (hn.cost_large i sign j α hlab w hw d)
        (hn.scale_loss i sign j α hlab w hw d)
  · obtain ⟨src, good⟩ := chartGoodSource_exists seed E' hE hroom B M i sign j a ha w hw d
    have common : chartAtomRate B.sourcePrecision rate a = B.sourcePrecision := by
      rcases ha with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
      · exact (main ⟨α, rfl⟩).elim
      · rfl
      · rfl
    exact ⟨src, good, fun q => ⟨common.trans_le (ChartGoodSource.precision good q), common.trans_le (ChartGoodSource.cost_lower good q)⟩⟩

private theorem chartUniformBounds_atLabelRates (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (rate : Bool × PacketLabel m → ℝ)
    (measured : ∀ i sign j α hα word hw direction q,
      let src := (B.sources i sign j α hα word hw direction).source q
      rate (sign, ⟨j.castSucc, α⟩) ≤ src.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ src.costLower) :
    ∃ U : UniformPacketBounds T E',
      U.threshold = B.threshold ∧
      U.constant = B.constant + max 1 (Real.log (max 1 M)) ∧
      (∀ i sign j a (ha : RequestedSourceObject R sign j a) w (hw : w ∈ R.derivatives) d,
        ChartGoodSource B M U.threshold i sign j a w d (U.sources i sign j a ha w hw d)) ∧
      (∀ t ht, (U.transition t ht).truncation = (B.transition t ht).truncation) ∧
      U.sourcePrecision = B.sourcePrecision ∧ U.joinPrecision = 1 ∧ U.sourceCount = B.sourceCount ∧
      ∀ s : PacketSourceIndex U, chartAtomRate B.sourcePrecision rate s.atom ≤ s.term.precision ∧
        chartAtomRate B.sourcePrecision rate s.atom ≤ s.term.costLower := by
  classical
  obtain ⟨U, hthr, hconstant, _, htrans, hprecision, hjoin, hcount⟩ :=
    chartUniformBoundsOfRawBounds J hm T seed E' hE hroom hM0 hM B hseed
  let select := chartGoodSource_with_labelRates seed E' hE hroom B M rate measured U.threshold hthr
  let V : UniformPacketBounds T E' := {
    U with
    sources := fun i sign j a ha w hw d => (select i sign j a ha w hw d).choose
    source_count := fun i sign j a ha w hw d => by
      rw [hcount]
      exact ChartGoodSource.count_le (select i sign j a ha w hw d).choose_spec.1
    source_precision := fun i sign j a ha w hw d q => by
      rw [hprecision]
      exact ChartGoodSource.precision (select i sign j a ha w hw d).choose_spec.1 q
    source_prefactor := fun i sign j a ha w hw d q => by
      rw [hconstant]
      exact ChartGoodSource.prefactor (select i sign j a ha w hw d).choose_spec.1 q
    source_cost_lower := fun i sign j a ha w hw d q => by
      rw [hprecision]
      exact ChartGoodSource.cost_lower (select i sign j a ha w hw d).choose_spec.1 q }
  refine ⟨V, hthr, hconstant, ?_, htrans, hprecision, hjoin, hcount, ?_⟩
  · intro i sign j a ha w hw d
    exact (select i sign j a ha w hw d).choose_spec.1
  · intro s
    exact (select s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction).choose_spec.2 s.index

/-- Differentiated bounds on the selected chart keep every label source rate. -/
theorem exists_chartBounds_of_rawBounds_atLabelRates (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E') (rate : Bool × PacketLabel m → ℝ)
    (measured : ∀ i sign j α hα word hw direction q,
      let src := (B.sources i sign j α hα word hw direction).source q
      rate (sign, ⟨j.castSucc, α⟩) ≤ src.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ src.costLower)
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (bt : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
      PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 t.budget)
    (hbt_pos : ∀ l sign j t ht hm, 0 < (bt l sign j t ht hm).cutoff)
    (hbt_terms : ∀ l sign j t ht hm, ∀ a ∈ (bt l sign j t ht hm).terms, a < max 0 t.budget + 1) :
    ∃ D : DifferentiatedPacketBounds T E',
      (∀ t ht, (D.transition t ht).truncation = (B.transition t ht).truncation) ∧
      (∀ l sign j t ht hm,
        (D.background_transition l sign j t ht hm).truncation = bt l sign j t ht hm) ∧
      (B.EveryColumn → ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      D.threshold = B.threshold ∧ D.normalization = B.normalization ∧
      (∀ s : PacketSourceIndex D.toUniformPacketBounds, s.term.mechanism.joinIndex = none) ∧
      D.sourcePrecision = B.sourcePrecision ∧ D.joinPrecision = 1 ∧
      D.joinWeight = 0 ∧ D.joinReserve = 1 / 2 ∧ D.sourceCount = B.sourceCount ∧
      ∀ s : PacketSourceIndex D.toUniformPacketBounds,
        chartAtomRate B.sourcePrecision rate s.atom ≤ s.term.precision ∧
          chartAtomRate B.sourcePrecision rate s.atom ≤ s.term.costLower := by
  classical
  obtain ⟨M, hM⟩ := hjets
  let M₀ : ℝ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM' : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M₀ := by
    intro l w hw x hx
    exact (hM l w hw x hx).trans (le_max_right 0 M)
  let L : ℝ := max 1 (Real.log (max 1 M₀))
  have hL₀ : 0 ≤ L := chartBackgroundLog_nonneg M₀
  have hL₁ : 1 ≤ L := one_le_chartBackgroundLog M₀
  obtain ⟨U, hthr, hUconstant, hUsources, hUtrans, hUprecision, hUjoinPrecision,
    hUsourceCount, measured'⟩ :=
    chartUniformBounds_atLabelRates J hm T seed E' hE hroom (M := M₀) hM₀ hM' B hseed rate measured
  have sourceGood (s : PacketSourceIndex U) :
      ChartGoodSource B M₀ U.threshold s.member s.sign s.band s.atom s.word s.direction
        (U.sources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction) :=
    hUsources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction
  have sourceNoJoin (s : PacketSourceIndex U) : s.term.mechanism.joinIndex = none :=
    ChartGoodSource.no_join (sourceGood s) s.index
  let lossData : FixedSourceLossData T E' U := {
    normalization := B.normalization
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    joinReserve := 1 / 2
    joinReserve_positive := by norm_num
    joinReserve_lt_one := by norm_num
    join_precision_room := by
      intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj }
  let Kbase : ℝ := U.constant
  have hKbase : 0 ≤ Kbase := U.constant_positive.le
  have hLbase : L ≤ Kbase := by
    dsimp [Kbase]
    rw [hUconstant]
    exact le_add_of_nonneg_left B.constant_positive.le
  have lossEvent : FixedSourceLossEvent T E' U lossData := by
    intro epsilon hepsilon
    obtain ⟨c₀, H₀, hH₀, hlevel⟩ := B.sourceLossEvent epsilon hepsilon
    refine ⟨c₀ + Kbase, H₀, hH₀, ?_⟩
    intro c H hc hH
    obtain ⟨hcnon, hinput⟩ := hlevel (c - Kbase) H (by linarith) hH
    refine ⟨by linarith, ?_⟩
    intro hbaseline
    have hbaselineB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := by
      simpa only [hthr] using hbaseline
    have hn := hinput hbaselineB
    let sourceFacts := fun s : PacketSourceIndex U =>
      ChartGoodSource.numerical (sourceGood s) epsilon (c - Kbase) H hn
    refine {
      cost_large := ?_
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_ }
    · intro s z hz hr
      exact ChartNumericalSourceFacts.cost_large (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
    · intro s hnone sign α w hw z hz hr hdem hdom
      have hα := hdem.requestedMainLabel
      exact (ChartNumericalSourceFacts.raw_loss (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign α hα w hw hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j α l hlab w hw z hz hr _hdem hdom
      have hnorm := chartBackgroundRawJet_norm_le J hm (hE s.member) hroom hM₀ hM'
        (roomSign := s.sign) (labelSign := sign) (roomBand := s.band) (labelBand := j)
        α l hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := ChartNumericalSourceFacts.cost_large (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone l w hw z hz hr
      have hnorm := chartBackgroundJet_norm_le J hm (hE s.member) hroom hM'
        (sign := s.sign) (j := s.band) (l := l) hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).background s.sign s.band l).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := ChartNumericalSourceFacts.cost_large (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s cutoff r hrule hd hl cos hcut hmech w hw z hz hr
      exact (ChartNumericalSourceFacts.rule_loss (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        cutoff r hrule hd hl cos hcut hmech w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone r hrule hband w hw z hz hr
      exact (ChartNumericalSourceFacts.normalization_loss (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        r hrule hband w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j l hjl z hz hr hdom
      exact (ChartNumericalSourceFacts.scale_loss (sourceFacts s) s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign j l hjl hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
  let D : DifferentiatedPacketBounds T E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := lossData
    sourceLossEvent := lossEvent
    background_transition := by
      intro l sign j t ht hmt
      let Q := bt l sign j t ht hmt
      have hterms : Q.terms = {0} :=
        chartBackgroundTruncation_terms_zero l sign j t.budget Q (hbt_pos l sign j t ht hmt)
      let evalData := fun i => chartBackgroundTransitionFormulaEvaluation seed E' hE hroom
        i l sign j t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := hbt_terms l sign j t ht hmt
        cutoff_positive := hbt_pos l sign j t ht hmt
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_
        zero_child := ?_ }
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
      · intro i h w hw z hz
        have hp := chartRoom_subset_preimage hroom sign j hz.1.1
        have hval : (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value none =
            (fun x => E.background (complexOrdinaryPart x) l) := by
          funext x
          change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
            (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 then
            E.background (complexOrdinaryPart x) l else 0) = _
          rw [chartSnocZero]
          simp
        rw [hE i |>.backgroundRaw_jet l sign (PacketLabel.child j 0 0) w z hp,
          hE i |>.background_jet sign ⟨j.val + 1, h⟩ l w z hp, hval]
    background_label_transition := by
      intro l sign j α t ht hα hlab
      let Q := chartBackgroundLabelTruncation (J := J) (hm := hm) l sign j α t.budget
      have hterms : Q.terms = {0} := by rfl
      let evalData := fun i => chartBackgroundLabelTransitionFormulaEvaluation seed E' hE hroom
        i l sign j α hα t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := ?_
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_ }
      · intro a ha
        rw [hterms] at ha
        simp only [Finset.mem_singleton] at ha
        subst a
        have h := le_max_left (0 : ℝ) t.budget
        linarith
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
    differentiated_background_join := by
      intro i sign j hj l w hw z hz hr
      have hp := chartRoom_subset_preimage hroom sign j hz.1
      rw [hE i |>.background_jet sign j l w z hp,
        hE i |>.background_jet sign ⟨j.val + 1, hj⟩ l w z hp, sub_self, norm_zero]
      exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le }
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hUtrans t ht
  · intro l sign j t ht hmt
    rfl
  · intro hEvery i u hstart hready
    have hreadyB : B.threshold.Ready (T.test i).path u := by
      change U.threshold.Ready (T.test i).path u at hready
      exact hthr ▸ hready
    have hraw := hEvery i u hstart hreadyB
    have hbg : ∀ sign j α l, RequestedBackgroundLabel R sign j α l →
        ∀ w ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
          z.re = u → B.threshold.Ready (T.test i).path z.re →
            logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j α l hlab w hw z hz hzu hr
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
          (BandRoom.belowSide_subset_domain _ hz))
    have hbgEnt : ∀ sign j (hj : 0 < j.val) α l, RequestedBackgroundLabel R sign j α l →
        (T.test i).path.scale j u / Real.rpow ((T.test i).path.referenceLog j u)
          ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional j →
        ∀ w ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
          z ∈ ((T.test i).geometry.room sign j).domain → B.threshold.Ready (T.test i).path z.re →
          |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
            (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
              R.collarWindowConstant * Real.log (2 + (T.test i).path.enteringExceptional j) →
              logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j hj α l hlab hEnter w hw z hcol hdom hr hwin
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw hdom)
    have hs := chartSafeColumn J hm B i hL₀ hraw (chartRawDomain J hm hE B hseed i)
      (fun sign j z hz hr => B.scale_large i sign j z hz hr)
      (fun sign j hj z hc hd hr => B.scale_large_entering i sign j hj z hc hd hr)
      hbg hbgEnt
    simpa [D, hthr, hUconstant] using hs
  · exact hthr
  · rfl
  · exact sourceNoJoin
  · exact hUprecision
  · exact hUjoinPrecision
  · rfl
  · rfl
  · exact hUsourceCount
  · exact measured'


#print axioms exists_chartBounds_of_rawBounds_atLabelRates

end Hilbert16.OneRateLayers
