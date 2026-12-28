import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.CoveredGrowth
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.Retest.FormalArray
/-!
# Label growth of a charge chart on controlled families
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem weightedFamily_liftedValue_eq_of_eq {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative) :
    g.value r = h.value (cast (congrArg LiftedFunction.Representative e) r) := by
  subst h
  rfl

private theorem weightedFamily_complexIndependentJet_const_zero {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

private theorem weightedFamily_exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
        Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
          A + c * L ≤ (|A| + |c|) * G := by
  let K₀ : ℝ := |A| + |c|
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop 6).eventually_ge_atTop P)
  refine ⟨max T 1, le_max_right _ _, ?_⟩
  intro L G s hTL hs hG
  have hL1 : 1 ≤ L := (le_max_right T 1).trans hTL
  have hLpos : 0 < L := by linarith
  have hExp : P * L ^ 6 ≤ Real.exp L := by
    exact (le_div_iff₀ (pow_pos hLpos 6)).mp (hT L ((le_max_left T 1).trans hTL))
  have hpow : Real.rpow L (s + 1) ≤ L ^ 5 := by
      calc
        Real.rpow L (s + 1) ≤ Real.rpow L (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L ^ 5 := Real.rpow_natCast L 5
  have hden : 0 < P * Real.rpow L (s + 1) :=
      mul_pos hP (Real.rpow_pos_of_pos hLpos _)
  have hden5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hLpos _)
  have hdenLe : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
      mul_le_mul_of_nonneg_left hpow hP.le
  have hLfrac : L ≤ Real.exp L / (P * L ^ 5) := by
      apply (le_div_iff₀ hden5).2
      calc
        L * (P * L ^ 5) = P * L ^ 6 := by ring
        _ ≤ Real.exp L := hExp
  have hfrac : Real.exp L / (P * L ^ 5) ≤
        Real.exp L / (P * Real.rpow L (s + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg L) hden hdenLe
  have hLG : L ≤ G := hLfrac.trans (hfrac.trans hG)
  have hK : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hcL : c * L ≤ |c| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have hAL : A + c * L ≤ K₀ * L := by
      dsimp [K₀]
      calc
        A + c * L ≤ |A| + |c| * L := add_le_add (le_abs_self A) hcL
        _ ≤ |A| * L + |c| * L := by nlinarith [abs_nonneg A, hL1]
        _ = (|A| + |c|) * L := by ring
  exact hAL.trans (mul_le_mul_of_nonneg_left hLG hK)


private theorem weightedFamily_locally_represented_of_eq
    {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d} {D₀ : Set ℂ}
    {input : ℂ → ComplexSpace d} (heq : g = h) (E : LiftedEvaluation g D₀ input)
    (z : ℂ) (hz : z ∈ D₀) :
    ∃ (W : Set ℂ) (r : h.Representative), IsOpen W ∧ z ∈ W ∧ h.tag r = E.lift ∧
      ∀ w ∈ W ∩ D₀, input w ∈ h.domain r ∧ ∀ word',
        E.jet word' w = complexIndependentJet word' (h.value r) (input w) := by
  cases heq
  exact E.locally_represented z hz


private theorem weightedFamily_scaleBounds (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide)
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, j ≤ l → (T.test i).path.referenceLog l z.re ≤
      (T.test i).path.referenceLog j z.re) :
    ∀ l, j ≤ l →
      ‖flagScales X.extension ((T.test i).input z) l‖ ≤
        Real.exp ((T.test i).path.referenceLog j z.re + 1) ∧
      |(flagScales X.extension ((T.test i).input z) l).re| ≤
        (((T.test i).geometry.determination sign j).scale j z).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hroom' : (T'.geometry.room sign j).start < z.re ∧
      (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
    simpa [BandRoom.domain] using hroom
  have hbg : ∀ q, (T'.geometry.determination sign j).background z q =
      X.extension.background (T'.ordinary.value z) q :=
    chartBackground_of_evaluation (X.jet array) X.nodes_pos (E i) sign j z hroom
  have hscale : ∀ l, flagScales X.extension (T'.input z) l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.extension T' hroom hbg l
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hroom'.1
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hroom
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [hrefpos l]) _
    have htermpos : 0 < T'.path.scale l z.re /
        (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by
      unfold FreePath.scale
      exact div_pos (Real.exp_pos _) hden
    exact (lt_of_lt_of_le htermpos hret).le
  intro l hjl
  have hlog : ((T'.geometry.determination sign j).logarithm l z).re ≤
      T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
    have hangular := T'.geometry.angular_real sign j l z hjl hroom
    have hangular' := abs_le.mp hangular
    linarith
  have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ ≤
      Real.exp (T'.path.referenceLog j z.re + 1) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hlog' := hlog
    have hgap' := hgap l hjl
    change ((T'.geometry.determination sign j).logarithm l z).re ≤ _ at hlog'
    linarith
  have hreal : |((T'.geometry.determination sign j).scale l z).re| ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    by_cases heq : l = j
    · subst l
      have hret := T'.geometry.retained_buffer sign j j z le_rfl hroom
      have hden : 0 < (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [hrefpos j]) _
      have htermpos : 0 < T'.path.scale j z.re / (1 + T'.path.referenceLog j z.re) ^
          T'.geometry.bufferPower := div_pos (by unfold FreePath.scale; positivity) hden
      have hscalePos : 0 < ((T'.geometry.determination sign j).scale j z).re :=
        lt_of_lt_of_le htermpos hret
      rw [abs_of_pos hscalePos]
    · have hjl' : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hlmem : l ∈ Finset.univ.filter (j < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl'⟩
      have hterm : 0 ≤ ((T'.geometry.determination sign j).scale l z).re := by
        have hret := T'.geometry.retained_buffer sign j l z hjl hroom
        have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
          pow_pos (by linarith [hrefpos l]) _
        have hpos : 0 < T'.path.scale l z.re /
            (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
          div_pos (Real.exp_pos _) hden
        exact (lt_of_lt_of_le hpos hret).le
      have hsingle := Finset.single_le_sum
        (fun q hq => (show 0 ≤ ((T'.geometry.determination sign j).scale q z).re from by
          have hret := T'.geometry.retained_buffer sign j q z
            (le_of_lt (Finset.mem_filter.mp hq).2) hroom
          have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
            pow_pos (by linarith [hrefpos q]) _
          have htermpos : 0 < T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^
              T'.geometry.bufferPower := div_pos (by unfold FreePath.scale; positivity) hden
          exact (lt_of_lt_of_le htermpos hret).le)) hlmem
      have hinw := T'.geometry.inward_buffer sign j z hroom (by
        exact hz.2)
      have hbuffer : 0 ≤ T'.path.scale j z.re / (T'.geometry.constant *
          Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1)) := by
        apply div_nonneg
        · unfold FreePath.scale
          positivity
        · exact le_of_lt (mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [hrefpos j]) _))
      have hsumMul : 2 * ((T'.geometry.determination sign j).scale l z).re ≤
          T'.geometry.sideWeight * ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re := by
        calc
          2 * ((T'.geometry.determination sign j).scale l z).re ≤
              2 * ∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re :=
            mul_le_mul_of_nonneg_left hsingle (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right T'.geometry.sideWeight_large hsum_nonneg
      have hinw' := hinw
      rw [FreePath.scale] at hinw'
      have hhalf : ((T'.geometry.determination sign j).scale l z).re ≤
          ((T'.geometry.determination sign j).scale j z).re := by
        have hside : 0 ≤ T'.geometry.sideWeight *
            ∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re :=
          mul_nonneg T'.geometry.sideWeight_positive.le hsum_nonneg
        nlinarith [hinw', hbuffer, hsumMul]
      rw [abs_of_nonneg hterm]
      exact hhalf
  constructor
  · rw [hscale l]
    exact hnorm
  · rw [hscale l]
    exact hreal

private theorem weightedFamily_inwardFloor {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide) :
    Real.exp ((T.test i).path.referenceLog j z.re) /
        (T.commonBound * Real.rpow ((T.test i).path.referenceLog j z.re)
          ((T.test i).geometry.sidePower + 1)) ≤
      (((T.test i).geometry.determination sign j).scale j z).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hstart : (T'.geometry.room sign j).start < z.re := by
    change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
    exact hroom.1
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hstart
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hroom
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [hrefpos l]) _
    have hpositive : 0 < T'.path.scale l z.re /
        (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by
      unfold FreePath.scale
      exact div_pos (Real.exp_pos _) hden
    exact (lt_of_lt_of_le hpositive hret).le
  have hpow : 0 < Real.rpow (T'.path.referenceLog j z.re)
      (T'.geometry.sidePower + 1) :=
    Real.rpow_pos_of_pos (by linarith [hrefpos j]) _
  have hden : 0 < T'.geometry.constant *
      Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
    mul_pos T'.geometry.constant_positive hpow
  have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
  have hfrac : Real.exp (T'.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      Real.exp (T'.path.referenceLog j z.re) /
        (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hdenLe
  have hinward := T'.geometry.inward_buffer sign j z hroom hz.2
  rw [FreePath.scale] at hinward
  have hleft : 0 ≤ T'.geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re :=
    mul_nonneg T'.geometry.sideWeight_positive.le hsum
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
      _ ≤ ((T'.geometry.determination sign j).scale j z).re := hinward
  exact hfrac.trans hpartial

set_option maxHeartbeats 1600000 in

private theorem weightedFamily_backgroundJetBound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    (hbg : ChartBackgroundEvaluation (X.jet array) X.nodes_pos E)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ chartPreimage T X.extension.domain)
    (Mbg : ℝ) (hMbg : ∀ x, complexOrdinaryPart x ∈
      Metric.ball (fun j => (b j : ℂ)) X.radius →
      ‖complexIndependentJet w
        (fun y => X.baseExtension.background (complexOrdinaryPart y) l) x‖ ≤ Mbg) :
    ‖(E.backgroundRaw l sign α).jet w z‖ ≤ max 1 Mbg := by
  have hOrdEq : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext j
    simp [PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hOrdBall : T.ordinary.value z ∈
      Metric.ball (fun j => (b j : ℂ)) X.radius := by
    have h := hz.2
    change T.ordinary.value z ∈ X.baseExtension.domain ∧
      T.ordinary.value z ∈ Metric.ball (fun j => (b j : ℂ)) X.radius at h
    exact h.2
  have hxBall : complexOrdinaryPart (T.input z) ∈
      Metric.ball (fun j => (b j : ℂ)) X.radius := by
    rw [hOrdEq]
    exact hOrdBall
  have hjet := hbg.2 l sign α w z hz
  by_cases hzero : α.2 = 0
  · have hformula : (flagBackgroundRaw X.extension l α).value none =
        (fun y => X.baseExtension.background (complexOrdinaryPart y) l) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero,
        MixedWeightedChart.extension, FlagChartExtension.restrict]
    rw [hjet, hformula]
    exact (hMbg (T.input z) hxBall).trans (le_max_right _ _)
  · rw [hjet]
    have hzeroFun : (flagBackgroundRaw X.extension l α).value none =
        (fun _ => (0 : ℂ)) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero]
    rw [hzeroFun]
    rw [weightedFamily_complexIndependentJet_const_zero]
    simp

private theorem weightedFamily_exceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.exceptional j := by
  classical
  cases h : P.uncappedAnchor j with
  | none => simp [FreePath.exceptional, h]
  | some x =>
      have hx := P.uncapped_positive j x h
      simp only [FreePath.exceptional, h]
      exact Real.log_nonneg (by linarith)

private theorem weightedFamily_enteringExceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  classical
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · exact weightedFamily_exceptional_nonneg P ⟨j.val - 1, by omega⟩
  · exact le_rfl

/-- Logarithm of a bounded jet: a norm `M₁ q^len` with `len ≤ nmax` gives the log bound
`log M₁ + nmax log (max 1 q)` of the plus-norm. Pure real estimate. -/
private theorem weightedFamily_logPlusNorm_pow_le (a : ℂ) (M₁ q : ℝ) (len nmax : ℕ)
    (hM₁ : 1 ≤ M₁) (hq : 0 < q) (hlen : len ≤ nmax) (ha : ‖a‖ ≤ M₁ * q ^ len) :
    logPlusNorm a ≤ Real.log M₁ + (nmax : ℝ) * Real.log (max 1 q) := by
  unfold logPlusNorm
  have hP1 : 1 ≤ max 1 q := le_max_left _ _
  have hqP : q ≤ max 1 q := le_max_right _ _
  have hpow : q ^ len ≤ (max 1 q) ^ nmax :=
    calc q ^ len ≤ (max 1 q) ^ len := pow_le_pow_left₀ hq.le hqP len
      _ ≤ (max 1 q) ^ nmax := pow_le_pow_right₀ hP1 hlen
  have hMpos : 0 < M₁ := by linarith
  have hbound : max 1 ‖a‖ ≤ M₁ * (max 1 q) ^ nmax := by
    apply max_le
    · have h1 : 1 ≤ (max 1 q) ^ nmax := one_le_pow₀ hP1
      nlinarith
    · calc ‖a‖ ≤ M₁ * q ^ len := ha
        _ ≤ M₁ * (max 1 q) ^ nmax := mul_le_mul_of_nonneg_left hpow hMpos.le
  have hpos : 0 < max 1 ‖a‖ := lt_max_of_lt_left one_pos
  calc Real.log (max 1 ‖a‖) ≤ Real.log (M₁ * (max 1 q) ^ nmax) := Real.log_le_log hpos hbound
    _ = Real.log M₁ + (nmax : ℝ) * Real.log (max 1 q) := by
        rw [Real.log_mul hMpos.ne' (pow_pos (by linarith) _).ne', Real.log_pow]

/-- The logarithm of the reciprocal of `r/(N+1)` is at most `log (N+1)` plus the modulus of `log r`. Pure
real estimate. -/
private theorem weightedFamily_log_max_inv_le (r N : ℝ) (hr : 0 < r) (hN : 0 ≤ N) :
    Real.log (max 1 (r / (N + 1))⁻¹) ≤ Real.log (N + 1) + |Real.log r| := by
  have hN1 : 0 < N + 1 := by linarith
  have hlogN : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have habs : 0 ≤ |Real.log r| := abs_nonneg _
  rw [inv_div]
  rcases le_total ((N + 1) / r) 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    linarith
  · rw [max_eq_right h, Real.log_div hN1.ne' hr.ne']
    have := neg_le_abs (Real.log r)
    linarith

/-- Raw jets of a central label: the family's evaluation is the central function on the central domain.
Source: `08-mixed.tex:209–305,1140–1151`. -/
private theorem weightedFamily_centralRawJet_eq (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hc : X.LabelCentral array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    T.input z ∈ X.centralDomain ∧
      ∀ w', (E.raw sign ⟨j.castSucc, α⟩).jet w' z =
        complexIndependentJet w' X.centralValue (T.input z) := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign label := hlabel
  have hraw : ((X.jet array).toCore X.nodes_pos).raw sign label = X.centralLifted := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign label = _
    by_cases hroot : j.val = 0
    · have hidx : j.castSucc = 0 := by
        apply Fin.ext
        simp [hroot]
      rw [mixedRaw, if_pos hidx]
    · have hidx : j.castSucc ≠ 0 := by
        intro h
        exact hroot (by simpa using congrArg Fin.val h)
      have hlast : (label.1 : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        have hv : j.val = m := by simpa [label] using congrArg Fin.val h
        omega
      have hnotabsent :
          ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label := by
        intro ha
        rcases hc with hzero | ⟨hnot, _⟩
        · exact (hroot hzero).elim
        · exact hnot (by change labelAbsent (X.jet array).tree sign label; exact ha)
      have hlead : j.val ≤ X.lead.val := by
        rcases hc with hzero | ⟨_, hlead⟩
        · omega
        · exact hlead
      have hprefix : X.prefixRaw sign label = X.centralLifted := by
        unfold MixedWeightedChart.prefixRaw
        have hlead' : label.1.val ≤ X.lead.val := by
          simpa [label] using hlead
        rw [if_pos hlead']
      unfold mixedRaw
      rw [if_neg hidx, if_neg hnotabsent, dif_neg hlast]
      exact hprefix
  obtain ⟨W, r, _, hW, _, hlocal⟩ :=
    weightedFamily_locally_represented_of_eq hraw (E.raw sign label) z hdom
  have hlocalAt := hlocal z ⟨hW, hdom⟩
  have hx : T.input z ∈ X.centralDomain := by
    simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction] using
      hlocalAt.1
  refine ⟨hx, ?_⟩
  intro w'
  calc
    (E.raw sign label).jet w' z =
        complexIndependentJet w' ((X.centralLifted).value r) (T.input z) :=
          hlocalAt.2 w'
    _ = complexIndependentJet w' X.centralValue (T.input z) := by
        simp [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]

/-- Central labels: the raw jets of the central function are bounded by an affine function of the reference
logarithm of the band, on every controlled family with the chart rooms and background evaluations, with
constants depending only on the smaller request. Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
private theorem weightedFamily_centralEstimate (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b) :
    ∃ A₀ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∀ i sign (j : Fin m) (α : Space j.val),
          (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) → X.LabelCentral array sign j α →
          ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
          (Tf.test i).geometry.error.value z.re ≤ 1 →
          (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
            (Tf.test i).path.referenceLog j z.re) →
          logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
            A₀ + c₁ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨C₀, ε₀, M₀, hC₀, hε₀, hM₀, hball⟩ := X.central_ball
  let M₁ : ℝ := max 1 M₀
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hM₁' : M₀ ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  refine ⟨Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * (|Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + 1)),
    (nmax : ℝ) * ((m : ℝ) + 1), ?_, ?_⟩
  · positivity
  intro R ι Tf Ev hjet hside hrooms hEv hL i sign j α hl hc w' hw z hz sampleMem herr hgap
  obtain ⟨hx₀, hjetEq⟩ := weightedFamily_centralRawJet_eq X array (Ev i) sampleMem hc
    (BandRoom.belowSide_subset_domain _ hz)
  have hlead : j ≤ X.lead := by
    rcases hc with h0 | ⟨_, h⟩
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exact h
  have hu : 1 < (Tf.test i).path.referenceLog j z.re :=
    (Tf.test i).geometry.reference_positive sign j j z.re
      (by
        have hroom := BandRoom.belowSide_subset_domain _ hz
        change ((Tf.test i).geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
        exact hroom.1)
  set u : ℝ := (Tf.test i).path.referenceLog j z.re with hu_def
  set W : ℝ := Real.exp (u + 1) with hW_def
  have hW : 1 ≤ W := by
    rw [hW_def]
    calc (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscaleW : ∀ l, j ≤ l → ‖flagScales X.baseExtension ((Tf.test i).input z) l‖ ≤ W := by
    intro l hjl
    have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap l hjl
    simpa [flagScales, MixedWeightedChart.extension, FlagChartExtension.restrict, hW_def, hu_def]
      using h.1
  obtain ⟨hana, hbnd⟩ := hball j hlead W hW ((Tf.test i).input z) hx₀ hscaleW
  set r : ℝ := ε₀ / (C₀ * W) ^ (m + 1) with hr_def
  have hr : 0 < r := by
    rw [hr_def]
    exact div_pos hε₀ (pow_pos (mul_pos (by linarith) (by linarith)) _)
  set δ : ℝ := r / ((nmax : ℝ) + 1) with hδ_def
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hlen : w'.length ≤ nmax := Finset.le_sup (f := List.length) hw
  have hlenR : (w'.length : ℝ) * δ < r := by
    have hnm : (w'.length : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hlen
    have h1 : (w'.length : ℝ) * δ ≤ (nmax : ℝ) * δ := mul_le_mul_of_nonneg_right hnm hδ.le
    have hq : (nmax : ℝ) / ((nmax : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    have heq : (nmax : ℝ) * δ = r * ((nmax : ℝ) / ((nmax : ℝ) + 1)) := by
      rw [hδ_def]
      ring
    have h2 : (nmax : ℝ) * δ < r := by
      rw [heq]
      nlinarith
    linarith
  have hy : (Tf.test i).input z ∈
      Metric.ball ((Tf.test i).input z) (r - (w'.length : ℝ) * δ) :=
    Metric.mem_ball_self (by linarith)
  have hjetBd := ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd w' hδ hy
  have hnorm : ‖complexIndependentJet w' X.centralValue ((Tf.test i).input z)‖ ≤
      M₁ * δ⁻¹ ^ w'.length := by
    have h1 : M₀ / δ ^ w'.length = M₀ * δ⁻¹ ^ w'.length := by
      rw [inv_pow, div_eq_mul_inv]
    calc ‖complexIndependentJet w' X.centralValue ((Tf.test i).input z)‖
        ≤ M₀ / δ ^ w'.length := hjetBd
      _ = M₀ * δ⁻¹ ^ w'.length := h1
      _ ≤ M₁ * δ⁻¹ ^ w'.length :=
          mul_le_mul_of_nonneg_right hM₁' (by positivity)
  have hpow := weightedFamily_logPlusNorm_pow_le
    (complexIndependentJet w' X.centralValue ((Tf.test i).input z)) M₁ δ⁻¹ w'.length nmax hM₁
    (inv_pos.mpr hδ) hlen hnorm
  have hinv := weightedFamily_log_max_inv_le r (nmax : ℝ) hr (by positivity)
  have hlogr : |Real.log r| ≤ |Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + u + 1) := by
    have hlogEq : Real.log r = Real.log ε₀ - ((m : ℝ) + 1) * (Real.log C₀ + (u + 1)) := by
      rw [hr_def, Real.log_div hε₀.ne' (pow_pos (mul_pos (by linarith) (by linarith)) _).ne',
        Real.log_pow, Real.log_mul (by linarith : C₀ ≠ 0) (Real.exp_pos _).ne',
        Real.log_exp]
      push_cast
      ring
    have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hnn : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + (u + 1)) := by
      apply mul_nonneg (by positivity)
      linarith
    rw [hlogEq]
    calc |Real.log ε₀ - ((m : ℝ) + 1) * (Real.log C₀ + (u + 1))|
        ≤ |Real.log ε₀| + |((m : ℝ) + 1) * (Real.log C₀ + (u + 1))| := abs_sub _ _
      _ = |Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + u + 1) := by
          rw [abs_of_nonneg hnn]
          ring
  have hnmax0 : (0 : ℝ) ≤ (nmax : ℝ) := Nat.cast_nonneg _
  calc logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z)
      = logPlusNorm (complexIndependentJet w' X.centralValue ((Tf.test i).input z)) := by
        rw [hjetEq w']
    _ ≤ Real.log M₁ + (nmax : ℝ) * Real.log (max 1 δ⁻¹) := hpow
    _ ≤ Real.log M₁ + (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) + |Real.log r|) := by
        gcongr
    _ ≤ Real.log M₁ + (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) +
          (|Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + u + 1))) := by
        gcongr
    _ = Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
          (nmax : ℝ) * (|Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + 1)) +
          (nmax : ℝ) * ((m : ℝ) + 1) * u := by
        ring

/-- Raw jets of a label of the final bands: on the room domain, the family's evaluation is the holomorphic
extraction of the final bin, for nonnegative charge, and zero otherwise. Source: `08-mixed.tex:664–675,1138–1183`. -/
private theorem weightedFamily_finalRawJet_eq (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hp : X.LabelFinal array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    (∀ hν : 0 ≤ X.charge α,
      T.input z ∈ (X.rawPres _ hν true (X.finalBin α)).extractDomain j.val ∧ ∀ w',
        (E.raw sign ⟨j.castSucc, α⟩).jet w' z =
          complexIndependentJet w' ((X.rawPres _ hν true (X.finalBin α)).extract j.val j.isLt.le α)
            (T.input z)) ∧
    (¬ 0 ≤ X.charge α → ∀ w', (E.raw sign ⟨j.castSucc, α⟩).jet w' z = 0) := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign label := hlabel
  obtain ⟨hj0, hnotabsent, hlead, hbin⟩ := hp
  have hroot : label.1 ≠ 0 := by
    intro h
    exact hj0 (congrArg Fin.val h)
  have hlast : label.1 ≠ Fin.last m := by
    intro h
    have hv : j.val = m := by simpa [label] using congrArg Fin.val h
    omega
  have hge : ¬ label.1.val ≤ X.lead.val := by
    have hv : label.1.val = j.val := rfl
    have hlt : X.lead.val < j.val := Fin.lt_def.mp hlead
    omega
  have hbinLt : ¬ label.1.val < X.binLimit := by
    have hv : label.1.val = j.val := rfl
    omega
  have hrawPrefix : ((X.jet array).toCore X.nodes_pos).raw sign label =
      X.prefixRaw sign label := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign label = _
    unfold mixedRaw
    have hnotabsent' :
        ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label := by
      change ¬ labelAbsent (X.jet array).tree sign label
      exact hnotabsent
    rw [if_neg hroot, if_neg hnotabsent', dif_neg hlast]
  refine ⟨fun hν => ?_, fun hneg w' => ?_⟩
  · have hprefix : X.prefixRaw sign label =
        ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres _ hν true (X.finalBin α)).extractDomain j.val)
          ((X.rawPres _ hν true (X.finalBin α)).extract j.val j.isLt.le α)
          ((X.rawPres _ hν true (X.finalBin α)).isOpen_extractDomain j.val)
          ((X.rawPres _ hν true (X.finalBin α)).analyticOnNhd_extract j.val j.isLt.le α) := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hge, dif_pos hν, if_neg hbinLt]
      rfl
    have hraw := hrawPrefix.trans hprefix
    obtain ⟨W, r, _, hW, _, hlocal⟩ :=
      weightedFamily_locally_represented_of_eq hraw (E.raw sign label) z hdom
    have hlocalAt := hlocal z ⟨hW, hdom⟩
    refine ⟨?_, fun w' => ?_⟩
    · simpa [ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
    · simpa [ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.2 w'
  · have hprefix : X.prefixRaw sign label = zeroLifted (FlagLift F) (n + k) := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hge, dif_neg hneg]
    have hraw := hrawPrefix.trans hprefix
    obtain ⟨W, r, _, hW, _, hlocal⟩ :=
      weightedFamily_locally_represented_of_eq hraw (E.raw sign label) z hdom
    have hlocalAt := hlocal z ⟨hW, hdom⟩
    calc
      (E.raw sign label).jet w' z =
          complexIndependentJet w' ((zeroLifted (FlagLift F) (n + k)).value r) (T.input z) :=
        hlocalAt.2 w'
      _ = 0 := by
        simp only [zeroLifted]
        exact congrFun (weightedFamily_complexIndependentJet_const_zero w') (T.input z)

/-- Final bands: for a label of the final bands, the raw jets on every controlled family with the chart rooms
and background evaluations are bounded by an affine function of the band scale and the reference logarithm,
with constants depending only on the label and the smaller request. Source: `08-mixed.tex:664–675,1138–1183`. -/
private theorem weightedFamily_finalEstimate (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (hp : X.LabelFinal array sign j α) :
    ∃ Af Bf Cf : ℝ, 0 ≤ Af ∧ 0 ≤ Bf ∧ 0 ≤ Cf ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∀ i, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
          (Tf.test i).geometry.error.value z.re ≤ 1 →
          (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
            (Tf.test i).path.referenceLog j z.re) →
          0 ≤ (Tf.test i).path.referenceLog j z.re →
          logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
            Af + Bf * (((Tf.test i).geometry.determination sign j).scale j z).re +
              Cf * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨hj0, hnotabsent, hlead, hbin⟩ := hp
  by_cases hν : 0 ≤ X.charge α
  · obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ := X.final_ball j α hbin hν
    let nmax : ℕ := L.derivatives.sup List.length
    have hnmax0 : (0 : ℝ) ≤ (nmax : ℝ) := Nat.cast_nonneg _
    have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hlogM : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left _ _)
    have hlogN : 0 ≤ Real.log ((nmax : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hBr : 0 ≤ |Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + 1) :=
      add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
    refine ⟨Real.log (max 1 M) + (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) +
        (|Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + 1))),
      c + (nmax : ℝ) * c, (nmax : ℝ) * ((m : ℝ) + 1), ?_, ?_, ?_, ?_⟩
    · exact add_nonneg hlogM (mul_nonneg hnmax0 (add_nonneg hlogN hBr))
    · exact add_nonneg hc (mul_nonneg hnmax0 hc)
    · exact mul_nonneg hnmax0 (by positivity)
    intro R ι Tf Ev hjet hside hrooms hEv hL i hlabel w' hw z hz sampleMem herr hgap hu0
    have hzdom : z ∈ (((Tf.test i).geometry.room sign j).domain) :=
      BandRoom.belowSide_subset_domain _ hz
    obtain ⟨hraw, _⟩ := weightedFamily_finalRawJet_eq X array (Ev i) sampleMem
      ⟨hj0, hnotabsent, hlead, hbin⟩ hzdom
    obtain ⟨hx₀, hjetEq⟩ := hraw hν
    have hσ0 : 0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
      have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
      exact le_trans (abs_nonneg _) (h.2)
    set u : ℝ := (Tf.test i).path.referenceLog j z.re with hu_def
    set σ : ℝ := (((Tf.test i).geometry.determination sign j).scale j z).re with hσ_def
    set W : ℝ := Real.exp (u + 1) with hW_def
    have hW : 1 ≤ W := by
      rw [hW_def]
      calc (1 : ℝ) = Real.exp 0 := by simp
        _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
    have hscaleW : ∀ l, j ≤ l → ‖flagScales X.baseExtension ((Tf.test i).input z) l‖ ≤ W := by
      intro l hjl
      have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap l hjl
      simpa [flagScales, MixedWeightedChart.extension, FlagChartExtension.restrict, hW_def,
        hu_def] using h.1
    have hscaleR : ∀ l, j ≤ l → |(flagScales X.baseExtension ((Tf.test i).input z) l).re| ≤ σ := by
      intro l hjl
      have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap l hjl
      simpa [flagScales, MixedWeightedChart.extension, FlagChartExtension.restrict, hσ_def] using h.2
    obtain ⟨hana, hbnd⟩ := hball W σ hW hσ0 ((Tf.test i).input z) hx₀ hscaleW hscaleR
    set r : ℝ := ε₀ * Real.exp (-(c * σ)) / (C₀ * W) ^ (m + 1) with hr_def
    have hr : 0 < r := by
      rw [hr_def]
      exact div_pos (mul_pos hε₀ (Real.exp_pos _)) (pow_pos (mul_pos (by linarith) (by linarith)) _)
    set δ : ℝ := r / ((nmax : ℝ) + 1) with hδ_def
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hlen : w'.length ≤ nmax := Finset.le_sup (f := List.length) hw
    have hlenR : (w'.length : ℝ) * δ < r := by
      have hnm : (w'.length : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hlen
      have h1 : (w'.length : ℝ) * δ ≤ (nmax : ℝ) * δ := mul_le_mul_of_nonneg_right hnm hδ.le
      have hq : (nmax : ℝ) / ((nmax : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have heq : (nmax : ℝ) * δ = r * ((nmax : ℝ) / ((nmax : ℝ) + 1)) := by
        rw [hδ_def]
        ring
      have h2 : (nmax : ℝ) * δ < r := by
        rw [heq]
        nlinarith
      linarith
    have hy : (Tf.test i).input z ∈
        Metric.ball ((Tf.test i).input z) (r - (w'.length : ℝ) * δ) :=
      Metric.mem_ball_self (by linarith)
    have hjetBd := ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd w' hδ hy
    set M₁ : ℝ := max 1 M * Real.exp (c * σ) with hM₁_def
    have hM₁ : 1 ≤ M₁ :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (mul_nonneg hc hσ0))
    have hnorm : ‖(Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z‖ ≤ M₁ * δ⁻¹ ^ w'.length := by
      rw [hjetEq w']
      calc _ ≤ M * Real.exp (c * σ) / δ ^ w'.length := hjetBd
        _ = M * Real.exp (c * σ) * δ⁻¹ ^ w'.length := by rw [inv_pow, div_eq_mul_inv]
        _ ≤ M₁ * δ⁻¹ ^ w'.length :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (by positivity)
    have hpow := weightedFamily_logPlusNorm_pow_le ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z)
      M₁ δ⁻¹ w'.length nmax hM₁ (inv_pos.mpr hδ) hlen hnorm
    have hinv : Real.log (max 1 δ⁻¹) ≤ Real.log ((nmax : ℝ) + 1) + |Real.log r| :=
      weightedFamily_log_max_inv_le r (nmax : ℝ) hr hnmax0
    have hlogr : |Real.log r| ≤ |Real.log ε₀| + (c * σ + ((m : ℝ) + 1) * (Real.log C₀ + u + 1)) := by
      have hlogEq : Real.log r = Real.log ε₀ -
          (c * σ + ((m : ℝ) + 1) * (Real.log C₀ + (u + 1))) := by
        rw [hr_def, Real.log_div (mul_pos hε₀ (Real.exp_pos _)).ne'
          (pow_pos (mul_pos (by linarith) (by linarith)) _).ne',
          Real.log_mul hε₀.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
          Real.log_mul (by linarith : C₀ ≠ 0) (lt_of_lt_of_le one_pos hW).ne', hW_def, Real.log_exp]
        push_cast
        ring
      have hQ : 0 ≤ c * σ + ((m : ℝ) + 1) * (Real.log C₀ + (u + 1)) := by
        have h1 : 0 ≤ c * σ := mul_nonneg hc hσ0
        have h2 : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + (u + 1)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      rw [hlogEq]
      calc |Real.log ε₀ - (c * σ + ((m : ℝ) + 1) * (Real.log C₀ + (u + 1)))|
          ≤ |Real.log ε₀| + |c * σ + ((m : ℝ) + 1) * (Real.log C₀ + (u + 1))| := abs_sub _ _
        _ = |Real.log ε₀| + (c * σ + ((m : ℝ) + 1) * (Real.log C₀ + u + 1)) := by
            rw [abs_of_nonneg hQ]
            ring
    have hlogM1 : Real.log M₁ = Real.log (max 1 M) + c * σ := by
      rw [hM₁_def, Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
    calc logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z)
        ≤ Real.log M₁ + (nmax : ℝ) * Real.log (max 1 δ⁻¹) := hpow
      _ ≤ Real.log M₁ + (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) + |Real.log r|) := by
          gcongr
      _ ≤ Real.log M₁ + (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) +
            (|Real.log ε₀| + (c * σ + ((m : ℝ) + 1) * (Real.log C₀ + u + 1)))) := by
          gcongr
      _ = Real.log (max 1 M) + (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) +
            (|Real.log ε₀| + ((m : ℝ) + 1) * (Real.log C₀ + 1))) +
            (c + (nmax : ℝ) * c) * σ + (nmax : ℝ) * ((m : ℝ) + 1) * u := by
          rw [hlogM1]
          ring
  · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
    intro R ι Tf Ev hjet hside hrooms hEv hL i hlabel w' hw z hz sampleMem herr hgap hu0
    have hzdom : z ∈ (((Tf.test i).geometry.room sign j).domain) :=
      BandRoom.belowSide_subset_domain _ hz
    have hzero := (weightedFamily_finalRawJet_eq X array (Ev i) sampleMem
      ⟨hj0, hnotabsent, hlead, hbin⟩ hzdom).2 hν w'
    rw [hzero]
    simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    simp

section WeightedFamilyBand

open scoped Topology

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

private theorem weightedFamilyBand_scaleStep_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]


private theorem weightedFamilyBand_scale_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact weightedFamilyBand_scaleStep_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm


private theorem weightedFamilyBand_analyticAt_scaleStep (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.1.2) q :=
        analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.1.1) q :=
        analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) q :=
        analyticAt_snd
      have hsum : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
            ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
            Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep


private theorem weightedFamilyBand_analyticAt_scaleStepIter (F : FlagSignature m k)
    (r : ℕ) (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero =>
      change AnalyticAt ℂ id q
      exact analyticAt_id
  | succ r ih =>
      have heq : (fun z => T^[Nat.succ r] z) = fun z => T (T^[r] z) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (weightedFamilyBand_analyticAt_scaleStep F (T^[r] q)).comp ih


private theorem weightedFamilyBand_scaleTransitionIter_snd (F : FlagSignature m k)
    (r : ℕ) (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  have hfst : ∀ r, (T^[r] (p, (0 : ComplexSpace m))).1 = p := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        simp only [T]
        exact ih
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [hfst, ih]


private theorem weightedFamilyBand_analyticAt_scaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k =>
      flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := weightedFamilyBand_analyticAt_scaleStepIter F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k => (T^[m] (z, 0)).2) =
      fun z => flagScaleVector F z.1 z.2 := by
    funext z
    simpa [flagScaleVector] using weightedFamilyBand_scaleTransitionIter_snd F m z
  rw [← heq]
  exact hout


private theorem weightedFamilyBand_analyticAt_complexOrdinaryPart
    (x : ComplexSpace (n + k)) : AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x


private theorem weightedFamilyBand_analyticAt_complexFreePart
    (x : ComplexSpace (n + k)) : AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x


private theorem weightedFamilyBand_analyticAt_flagScales (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (weightedFamilyBand_analyticAt_complexOrdinaryPart x)).prod
      (weightedFamilyBand_analyticAt_complexFreePart x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (weightedFamilyBand_analyticAt_scaleVector F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale


private theorem weightedFamilyBand_analyticAt_weightLog (X : MixedWeightedChart word A)
    (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ X.baseExtension.domain) :
    AnalyticAt ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode) x := by
  have hs := weightedFamilyBand_analyticAt_flagScales X.baseExtension x hx
  have hsum : AnalyticAt ℂ
      (fun y : ComplexSpace (n + k) =>
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hs) l)
  have hbg : AnalyticAt ℂ
      (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode) x :=
    (X.baseExtension.background_analytic X.binNode _ hx).comp
      (weightedFamilyBand_analyticAt_complexOrdinaryPart x)
  exact hsum.add hbg


private theorem weightedFamilyBand_binModulus_eq_exp
    (X : MixedWeightedChart word A) (y : ComplexSpace (n + k)) :
    binModulus X.extension X.binNode y = Real.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re := by
  have hdep := weightedFamilyBand_scale_dependent F
    (X.baseExtension.background (complexOrdinaryPart y)) (complexFreePart y) X.bin_dependent
  have hdep' : flagScales X.baseExtension y X.binNode = Complex.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode) := by
    simpa [flagScales] using hdep
  rw [show binModulus X.extension X.binNode y =
      ‖flagScales X.extension y X.binNode‖ by rfl,
    show flagScales X.extension y X.binNode = flagScales X.baseExtension y X.binNode by rfl,
    hdep']
  exact Complex.norm_exp _


private noncomputable def weightedFamilyBand_wordsOfLengthAtMost {d : ℕ} (N : ℕ) :
    Finset (List (ComplexDerivativeSlot d)) :=
  (List.finite_length_le (ComplexDerivativeSlot d) N).toFinset


private theorem weightedFamilyBand_uniformWeightJetBound
    (X : MixedWeightedChart word A) (N : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ N →
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
        (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r,
          binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cw / r ^ N := by
  classical
  let Vs := weightedFamilyBand_wordsOfLengthAtMost (d := n + k) N
  have hVs : Vs.Nonempty := by
    refine ⟨[], ?_⟩
    simp [Vs, weightedFamilyBand_wordsOfLengthAtMost]
  let CwOf := fun v : List (ComplexDerivativeSlot (n + k)) =>
    Classical.choose (X.weight_jet_bound v)
  have hCwOf : ∀ v, 0 ≤ CwOf v ∧
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
        (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r,
          binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤
          CwOf v / r ^ v.length := by
    intro v
    exact Classical.choose_spec (X.weight_jet_bound v)
  let Cw := Vs.sup' hVs CwOf
  have hCw_nonneg : 0 ≤ Cw := by
    have hnil : [] ∈ Vs := by simp [Vs, weightedFamilyBand_wordsOfLengthAtMost]
    exact le_trans ((hCwOf ([] : List (ComplexDerivativeSlot (n + k)))).1)
      (Finset.le_sup' CwOf hnil)
  refine ⟨Cw, hCw_nonneg, ?_⟩
  intro v hv p x₀ r g hr hr1 hga hmod hosc
  have hvSet : v ∈ Vs := by
    simp [Vs, weightedFamilyBand_wordsOfLengthAtMost, hv]
  have hCvw : CwOf v ≤ Cw := Finset.le_sup' CwOf hvSet
  have hraw := (hCwOf v).2 p x₀ r g hr hr1 hga hmod hosc
  have hpow : r ^ N ≤ r ^ v.length := pow_le_pow_of_le_one hr.le hr1 hv
  have hfirst : CwOf v / r ^ v.length ≤ Cw / r ^ v.length :=
    div_le_div_of_nonneg_right hCvw (pow_nonneg hr.le _)
  have hsecond : Cw / r ^ v.length ≤ Cw / r ^ N :=
    div_le_div_of_nonneg_left hCw_nonneg (pow_pos hr N) hpow
  exact hraw.trans (hfirst.trans hsecond)


private theorem weightedFamilyBand_contDiffWeightOnBinAnnulus
    (X : MixedWeightedChart word A) (q p : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (X.binAnnulus p) := by
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hxbase : complexOrdinaryPart x ∈ X.baseExtension.domain := by
    have hxext := hx.1
    have hxrestrict : complexOrdinaryPart x ∈ X.baseExtension.domain ∧
        complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius := by
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using hxext
    exact hxrestrict.1
  have hlog := weightedFamilyBand_analyticAt_weightLog X x hxbase
  have hlogRe : AnalyticAt ℝ
      (fun y => ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re) x := by
    exact (Complex.reCLM.analyticAt _).comp (hlog.restrictScalars (𝕜 := ℝ))
  have hmodAt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ComplexSpace (n + k) => binModulus X.extension X.binNode y) x := by
    rw [show (fun y : ComplexSpace (n + k) => binModulus X.extension X.binNode y) =
      fun y => Real.exp (((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re) by
        funext y
        exact weightedFamilyBand_binModulus_eq_exp X y]
    exact (analyticAt_rexp.comp hlogRe).contDiffAt
  have hmodpos : 0 < binModulus X.extension X.binNode x := by
    exact lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (p - 1)) hx.2.1
  have hbinAt : ContDiffAt ℝ (⊤ : ℕ∞) (binWeight q)
      (binModulus X.extension X.binNode x) :=
    (contDiffOn_binWeight q).contDiffAt (isOpen_Ioi.mem_nhds hmodpos)
  have hweightAt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ComplexSpace (n + k) => binWeight q (binModulus X.extension X.binNode y)) x :=
    hbinAt.comp x hmodAt
  have hcastAt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ComplexSpace (n + k) =>
        Complex.ofRealCLM (binWeight q (binModulus X.extension X.binNode y))) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hweightAt
  simpa [MixedWeightedChart.weight] using hcastAt.contDiffWithinAt


private theorem weightedFamilyBand_jet_eqOn_open {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : EqOn f g U) :
    ∀ (v : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ U →
      complexIndependentJet v f x = complexIndependentJet v g x := by
  intro v
  induction v with
  | nil =>
      intro x hx
      exact hfg hx
  | cons slot v ih =>
      intro x hx
      have hnear : complexIndependentJet v f =ᶠ[𝓝 x] complexIndependentJet v g := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      simp only [complexIndependentJet]
      rw [hnear.fderiv_eq]


private theorem weightedFamilyBand_jet_smooth {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ v : List (ComplexDerivativeSlot d),
      ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet v f) U := by
  intro v
  induction v with
  | nil => exact hf
  | cons slot v ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const


private theorem weightedFamilyBand_jet_finsum {d : ℕ} {ι : Type}
    (S : Finset ι) (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hU : IsOpen U) (hsmooth : ∀ a, a ∈ S → ContDiffOn ℝ (⊤ : ℕ∞) (f a) U) :
    ∀ (v : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ U →
      complexIndependentJet v (fun y => ∑ a ∈ S, f a y) x =
        ∑ a ∈ S, complexIndependentJet v (f a) x := by
  intro v
  induction v with
  | nil =>
      intro x hx
      rfl
  | cons slot v ih =>
      intro x hx
      have hnear : complexIndependentJet v (fun y => ∑ a ∈ S, f a y) =ᶠ[𝓝 x]
          fun y => ∑ a ∈ S, complexIndependentJet v (f a) y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hdiff : ∀ a ∈ S, DifferentiableAt ℝ (complexIndependentJet v (f a)) x := by
        intro a ha
        exact ((weightedFamilyBand_jet_smooth hU (hsmooth a ha) v).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp)
      obtain ⟨j, imaginary⟩ := slot
      simp only [complexIndependentJet]
      rw [hnear.fderiv_eq, fderiv_fun_sum hdiff]
      exact sum_apply _ _ _


private theorem weightedFamilyBand_cauchy_short_words {d : ℕ}
    {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R M : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x₀ R))
    (hbnd : ∀ x ∈ Metric.ball x₀ R, ‖f x‖ ≤ M) (N : ℕ) :
    ∀ v : List (ComplexDerivativeSlot d), v.length ≤ N →
      ‖complexIndependentJet v f x₀‖ ≤ max 1 M * (((N : ℝ) + 1) / R) ^ N := by
  intro v hv
  let M₁ := max 1 M
  let δ : ℝ := R / ((N : ℝ) + 1)
  let Q : ℝ := ((N : ℝ) + 1) / R
  have hM1 : 0 ≤ M₁ := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hMle : M ≤ M₁ := le_max_right _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc
      (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
      _ = ((N : ℝ) + 1) / 1 := by ring
      _ ≤ ((N : ℝ) + 1) / R :=
        div_le_div_of_nonneg_left (by positivity) hR hR1
  have hlen : (v.length : ℝ) ≤ N := by exact_mod_cast hv
  have hshare : (v.length : ℝ) * δ < R := by
    have hlenlt : (v.length : ℝ) < (N : ℝ) + 1 := by linarith
    have hfrac : (v.length : ℝ) / ((N : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).2 hlenlt
    calc
      (v.length : ℝ) * δ = R * ((v.length : ℝ) / ((N : ℝ) + 1)) := by
        dsimp [δ]
        field_simp
      _ < R * 1 := mul_lt_mul_of_pos_left hfrac hR
      _ = R := by ring
  have hcenter : x₀ ∈ Metric.ball x₀ (R - (v.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    rw [dist_self]
    exact sub_pos.mpr hshare
  have hjet := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    hana (fun x hx => (hbnd x hx).trans hMle) v hδ (y := x₀) hcenter
  have hinv : δ⁻¹ = Q := by
    dsimp [δ, Q]
    field_simp
  have hscale : M₁ / δ ^ v.length = M₁ * Q ^ v.length := by
    rw [div_eq_mul_inv, ← inv_pow, hinv]
  have hfirst : ‖complexIndependentJet v f x₀‖ ≤ M₁ * Q ^ v.length := by
    calc
      _ ≤ M₁ / δ ^ v.length := hjet
      _ = M₁ * Q ^ v.length := hscale
  have hpow : Q ^ v.length ≤ Q ^ N := pow_le_pow_right₀ hQ hv
  exact hfirst.trans (mul_le_mul_of_nonneg_left hpow hM1)


private theorem weightedFamilyBand_uniformJetProductBound
    (X : MixedWeightedChart word A) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ N →
      ∀ (f g : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
        (U : Set (ComplexSpace (n + k))) (Mf Mg : ℝ),
        IsOpen U → x ∈ U →
        ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
        (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
          ‖complexIndependentJet q f x‖ ≤ Mf) →
        (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
          ‖complexIndependentJet q g x‖ ≤ Mg) →
        ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ B * Mf * Mg := by
  classical
  let Vs := weightedFamilyBand_wordsOfLengthAtMost (d := n + k) N
  have hVs : Vs.Nonempty := by
    refine ⟨[], ?_⟩
    simp [Vs, weightedFamilyBand_wordsOfLengthAtMost]
  let Bof := fun v : List (ComplexDerivativeSlot (n + k)) =>
    Classical.choose (MixedWeightedChart.jet_mul_bound v)
  have hBof : ∀ v, 0 ≤ Bof v ∧ ∀ (f g : ComplexSpace (n + k) → ℂ)
      (x : ComplexSpace (n + k)) (U : Set (ComplexSpace (n + k))) (Mf Mg : ℝ),
      IsOpen U → x ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
      (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
        ‖complexIndependentJet q f x‖ ≤ Mf) →
      (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
        ‖complexIndependentJet q g x‖ ≤ Mg) →
      ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ Bof v * Mf * Mg := by
    intro v
    rcases Classical.choose_spec (MixedWeightedChart.jet_mul_bound v) with ⟨hB, hb⟩
    refine ⟨hB, ?_⟩
    intro f g x U Mf Mg hU hx hf hg hF hG
    have hMf : 0 ≤ Mf := by
      have h := hF [] (by simp)
      exact (norm_nonneg _).trans h
    have hMg : 0 ≤ Mg := by
      have h := hG [] (by simp)
      exact (norm_nonneg _).trans h
    exact hb f g x U Mf Mg hU hx hf hg hF hG
  let B := Vs.sup' hVs Bof
  have hnil : ([] : List (ComplexDerivativeSlot (n + k))) ∈ Vs := by
    simp [Vs, weightedFamilyBand_wordsOfLengthAtMost]
  have hB : 0 ≤ B := le_trans ((hBof ([] : List (ComplexDerivativeSlot (n + k)))).1)
    (Finset.le_sup' Bof hnil)
  refine ⟨B, hB, ?_⟩
  intro v hv f g x U Mf Mg hU hx hf hg hF hG
  have hvSet : v ∈ Vs := by simp [Vs, weightedFamilyBand_wordsOfLengthAtMost, hv]
  have hBv : Bof v ≤ B := Finset.le_sup' Bof hvSet
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans (hF [] (by simp))
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hG [] (by simp))
  calc
    ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ Bof v * Mf * Mg :=
      (hBof v).2 f g x U Mf Mg hU hx hf hg hF hG
    _ = Bof v * (Mf * Mg) := by ring
    _ ≤ B * (Mf * Mg) := mul_le_mul_of_nonneg_right hBv (mul_nonneg hMf hMg)
    _ = B * Mf * Mg := by ring


private theorem weightedFamilyBand_weightedValueJetNorm
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) (p : ℤ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hBinU : U ⊆ X.binAnnulus p)
    (hExtractAna : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U)
    (x : ComplexSpace (n + k)) (hx : x ∈ U) (N : ℕ) (Cw Mg : ℝ)
    (hCw : 0 ≤ Cw) (hMg : 0 ≤ Mg)
    (hweight : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) x‖ ≤ Cw)
    (hextract : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x‖ ≤ Mg) :
    ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x‖ ≤
        3 * (Classical.choose (weightedFamilyBand_uniformJetProductBound X N)) * Cw * Mg := by
  classical
  let B := Classical.choose (weightedFamilyBand_uniformJetProductBound X N)
  have hB : 0 ≤ B := (Classical.choose_spec (weightedFamilyBand_uniformJetProductBound X N)).1
  let Sbin : Finset ℤ := {p - 1, p, p + 1}
  let f : ℤ → ComplexSpace (n + k) → ℂ := fun q y =>
    (X.weight q y : ℂ) * (X.rawPres ν hν stage q).extract j.val j.isLt.le α y
  have hsumEq : EqOn (X.weightedValue ν hν stage j.val j.isLt.le α)
      (fun y => ∑ q ∈ Sbin, f q y) U := by
    intro y hy
    exact X.weightedValue_eq_sum ν hν stage j.val j.isLt.le α p (hBinU hy)
  have hWeightSmooth : ∀ q, q ∈ Sbin →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (X.weight q y : ℂ)) U := by
    intro q hq
    exact (weightedFamilyBand_contDiffWeightOnBinAnnulus X q p).mono hBinU
  have hExtractSmooth : ∀ q, q ∈ Sbin →
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U := by
    intro q hq
    have he : AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U :=
      hExtractAna q (by simpa [Sbin] using hq)
    exact (he.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have htermSmooth : ∀ q, q ∈ Sbin → ContDiffOn ℝ (⊤ : ℕ∞) (f q) U := by
    intro q hq
    exact (hWeightSmooth q hq).mul (hExtractSmooth q hq)
  have hsumSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ Sbin, f q y) U := by
    apply ContDiffOn.sum
    intro q hq
    exact (htermSmooth q (by simpa [Sbin] using hq))
  have hcard : Sbin.card ≤ 3 := by
    have h1 : p - 1 ≠ p := by omega
    have h2 : p - 1 ≠ p + 1 := by omega
    have h3 : p ≠ p + 1 := by omega
    simp [Sbin, h1, h2, h3]
  have hcardR : (Sbin.card : ℝ) ≤ 3 := by exact_mod_cast hcard
  intro v hv
  have hjetEq := weightedFamilyBand_jet_eqOn_open hU hsumEq v x hx
  have hjetSum := weightedFamilyBand_jet_finsum Sbin f U hU htermSmooth v x hx
  have hnormSum :
      ‖complexIndependentJet v (fun y => ∑ q ∈ Sbin, f q y) x‖ ≤
        ∑ q ∈ Sbin, ‖complexIndependentJet v (f q) x‖ := by
    rw [hjetSum]
    exact norm_sum_le _ _
  calc
    ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x‖ =
        ‖complexIndependentJet v (fun y => ∑ q ∈ Sbin, f q y) x‖ := by rw [hjetEq]
    _ ≤ ∑ q ∈ Sbin, ‖complexIndependentJet v (f q) x‖ := hnormSum
    _ ≤ ∑ q ∈ Sbin, B * Cw * Mg := by
      apply Finset.sum_le_sum
      intro q hq
      have hsmoothW : ∀ u : List (ComplexDerivativeSlot (n + k)),
          u.length ≤ v.length → ‖complexIndependentJet u (fun y => (X.weight q y : ℂ)) x‖ ≤ Cw :=
        fun u hu => hweight q u (hu.trans hv)
      have hsmoothE : ∀ u : List (ComplexDerivativeSlot (n + k)),
          u.length ≤ v.length →
            ‖complexIndependentJet u ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x‖ ≤ Mg :=
        fun u hu => hextract q (by simpa [Sbin] using hq) u (hu.trans hv)
      have hExtAna : AnalyticOnNhd ℂ
          ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U :=
        hExtractAna q (by simpa [Sbin] using hq)
      have hExtSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
          ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U :=
        (hExtAna.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
      have hmul := (Classical.choose_spec (weightedFamilyBand_uniformJetProductBound X N)).2
        v hv (fun y => (X.weight q y : ℂ))
        ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x U Cw Mg
        hU hx (hWeightSmooth q (by simpa [Sbin] using hq))
        hExtSmooth hsmoothW hsmoothE
      exact hmul
    _ ≤ 3 * B * Cw * Mg := by
      calc
        _ = (Sbin.card : ℝ) * (B * Cw * Mg) := by simp [Finset.sum_const]
        _ = (B * (Cw * Mg)) * (Sbin.card : ℝ) := by ring
        _ ≤ (B * (Cw * Mg)) * 3 :=
          mul_le_mul_of_nonneg_left hcardR (mul_nonneg hB (mul_nonneg hCw hMg))
        _ = 3 * B * Cw * Mg := by ring


private theorem weightedFamilyBand_weightedValueCauchyBound
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) (p : ℤ) (x₀ : ComplexSpace (n + k)) (N : ℕ)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx₀U : x₀ ∈ U) (hUball : U ⊆ Metric.ball x₀ r)
    (hBinU : U ⊆ X.binAnnulus p)
    (hExtractAnaBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α)
        (Metric.ball x₀ r))
    (Mext : ℝ)
    (hExtractBoundBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ x ∈ Metric.ball x₀ r,
        ‖(X.rawPres ν hν stage q).extract j.val j.isLt.le α x‖ ≤ Mext)
    (hMext : 0 ≤ Mext)
    (g : ComplexSpace (n + k) → ℂ)
    (hga : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hosc : ∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ Real.log 2) :
    ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x₀‖ ≤
        3 * (Classical.choose (weightedFamilyBand_uniformJetProductBound X N)) *
          ((Classical.choose (weightedFamilyBand_uniformWeightJetBound X N)) / r ^ N) *
          (max 1 Mext * (((N : ℝ) + 1) / r) ^ N) := by
  let Cw := Classical.choose (weightedFamilyBand_uniformWeightJetBound X N)
  have hCw : 0 ≤ Cw := (Classical.choose_spec (weightedFamilyBand_uniformWeightJetBound X N)).1
  have hweight := (Classical.choose_spec (weightedFamilyBand_uniformWeightJetBound X N)).2
  let Mg : ℝ := max 1 Mext * (((N : ℝ) + 1) / r) ^ N
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  have hweight' : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) x₀‖ ≤ Cw / r ^ N := by
    intro q v hv
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    exact hweight v hv q x₀ r g hr hr1 hga hmod
      (fun x hx => (hosc x hx).trans hlog2le)
  have hExtractJet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x₀‖ ≤ Mg := by
    intro q hq v hv
    have hana := hExtractAnaBall q hq
    have hbnd : ∀ x ∈ Metric.ball x₀ r,
        ‖(X.rawPres ν hν stage q).extract j.val j.isLt.le α x‖ ≤ Mext :=
      hExtractBoundBall q hq
    have hC := weightedFamilyBand_cauchy_short_words hr hr1 hana hbnd N v hv
    dsimp [Mg]
    exact hC
  
  intro v hv
  have hExtractAnaU : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U := by
    intro q hq
    exact (hExtractAnaBall q hq).mono hUball
  have hnorm := weightedFamilyBand_weightedValueJetNorm X ν hν stage j α p
    U hU hBinU hExtractAnaU x₀ hx₀U N
    (Cw / r ^ N) Mg (div_nonneg hCw (pow_nonneg hr.le _)) hMg hweight' hExtractJet
  simpa [Mg, Cw] using hnorm v hv


private theorem weightedFamilyBand_background_lipschitz
    (X : MixedWeightedChart word A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ComplexSpace n,
      x ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) →
      y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) →
      ∀ l : Fin m,
        ‖X.baseExtension.background y l - X.baseExtension.background x l‖ ≤
          L * ‖y - x‖ := by
  classical
  let center : ComplexSpace n := fun q => (b q : ℂ)
  let U : Set (ComplexSpace n) := Metric.ball center (4 * X.radius)
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUsub : U ⊆ X.baseExtension.domain := by
    intro q hq
    exact (X.ball_inside hq).1.1.1
  have hclosedsub : Metric.closedBall center (3 * X.radius) ⊆ U := by
    intro q hq
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_closedBall.mp hq
    have hR : 0 < X.radius := X.radius_pos
    have : dist q center ≤ 3 * X.radius := hdist
    linarith
  have hcompact : IsCompact (Metric.closedBall center (3 * X.radius)) :=
    isCompact_closedBall center (3 * X.radius)
  let f : Fin m → ComplexSpace n → ℂ := fun l q => X.baseExtension.background q l
  have hfcont : ∀ l, ContinuousOn (f l) (Metric.closedBall center (3 * X.radius)) := by
    intro l
    exact ((X.baseExtension.background_analytic l).continuousOn.mono hUsub).mono hclosedsub
  have hcf : ∀ l : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (f l) U := by
    intro l
    exact ((AnalyticOnNhd.restrictScalars (𝕜 := ℝ)
      (X.baseExtension.background_analytic l)).mono hUsub).contDiffOn_of_completeSpace
  have hfd : ∀ l : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (f l)) U := by
    intro l
    exact (hcf l).fderiv_of_isOpen hUopen (by simp)
  let Lof : Fin m → ℝ := fun l => max 0 (Classical.choose
    (hcompact.exists_bound_of_continuousOn
      ((hfd l).continuousOn.norm.mono hclosedsub)))
  have hLof : ∀ l q, q ∈ Metric.closedBall center (3 * X.radius) →
      ‖fderiv ℝ (f l) q‖ ≤ Lof l := by
    intro l q hq
    have hbound := Classical.choose_spec
      (hcompact.exists_bound_of_continuousOn ((hfd l).continuousOn.norm.mono hclosedsub)) q hq
    have hnonneg : 0 ≤ ‖fderiv ℝ (f l) q‖ := norm_nonneg _
    have hbound' : ‖fderiv ℝ (f l) q‖ ≤
        Classical.choose (hcompact.exists_bound_of_continuousOn
          ((hfd l).continuousOn.norm.mono hclosedsub)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound
    exact hbound'.trans (le_max_right 0 _)
  let L : ℝ := ∑ l : Fin m, Lof l
  have hL : 0 ≤ L := Finset.sum_nonneg fun l _ => le_max_left 0 _
  have hcomponent : ∀ l x y, x ∈ Metric.ball center (2 * X.radius) →
      y ∈ Metric.ball center (2 * X.radius) →
      ‖f l y - f l x‖ ≤ Lof l * ‖y - x‖ := by
    intro l x y hx hy
    have hdiff : ∀ q, q ∈ Metric.ball center (2 * X.radius) → DifferentiableAt ℝ (f l) q := by
      intro q hq
      have hqU : q ∈ U := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hq
        change dist q center < 4 * X.radius
        linarith [X.radius_pos]
      exact (hcf l).contDiffAt (hUopen.mem_nhds hqU) |>.differentiableAt (by simp)
    have hderivBound : ∀ q, q ∈ Metric.ball center (2 * X.radius) →
        ‖fderiv ℝ (f l) q‖ ≤ Lof l := by
      intro q hq
      apply hLof l q
      apply Metric.mem_closedBall.mpr
      have hdist := Metric.mem_ball.mp hq
      change dist q center ≤ 3 * X.radius
      linarith [X.radius_pos]
    exact (convex_ball center (2 * X.radius)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hderivBound hx hy
  have hsingle : ∀ l, Lof l ≤ L := by
    intro l
    change Lof l ≤ ∑ q : Fin m, Lof q
    apply Finset.single_le_sum
    · intro q hq
      dsimp [Lof]
      exact le_max_left 0 _
    · exact Finset.mem_univ l
  refine ⟨L, hL, ?_⟩
  intro x y hx hy l
  calc
    ‖X.baseExtension.background y l - X.baseExtension.background x l‖
        = ‖f l y - f l x‖ := rfl
    _ ≤ Lof l * ‖y - x‖ := hcomponent l x y hx hy
    _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_right (hsingle l) (norm_nonneg _)


private theorem weightedFamilyBand_ordinaryPart_lipschitz
    (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart y - complexOrdinaryPart x‖ ≤ ‖y - x‖ := by
  have heq : complexOrdinaryPart y - complexOrdinaryPart x =
      complexOrdinaryPart (y - x) := by
    funext q
    simp [complexOrdinaryPart]
  rw [heq, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro q
  exact norm_le_pi_norm (y - x) (Fin.castAdd k q)


private theorem weightedFamilyBand_weightLog_oscillation
    (X : MixedWeightedChart word A) (j : Fin m) (hbin : j.val < X.binLimit)
    : ∃ Cpt ε : ℝ, 1 ≤ Cpt ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x₀ : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
        ∀ y : ComplexSpace (n + k), ‖y - x₀‖ < ε / (Cpt * W) ^ (m + 1) →
      ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension y l +
            X.baseExtension.background (complexOrdinaryPart y) X.binNode) -
        (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension x₀ l +
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ ≤ Real.log 2 := by
  classical
  obtain ⟨Cpt, hCpt, hmotion⟩ := X.point_motion
  obtain ⟨Lbg, hLbg, hbg⟩ := weightedFamilyBand_background_lipschitz X
  let coeffSum : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  let ε : ℝ := Real.log 2 / (coeffSum + Lbg + 1)
  have hε : 0 < ε := by dsimp [ε, coeffSum]; positivity
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hε1 : ε ≤ 1 := by
    have hcoef : 0 ≤ coeffSum := by dsimp [coeffSum]; positivity
    have hL : 0 ≤ Lbg := hLbg
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  refine ⟨Cpt, ε, hCpt, hε, hε1, ?_⟩
  intro x₀ W hW hOrd hscales y hy
  have hden : 1 ≤ (Cpt * W) ^ (m + 1) := by
    have hprod : 1 ≤ Cpt * W := by
      exact one_le_mul_of_one_le_of_one_le hCpt hW
    exact one_le_pow₀ hprod
  have hpt := hmotion j W ε hW hε hε1 x₀ y hOrd (by
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using hscales) hy
  have hOrdY : complexOrdinaryPart y ∈ Metric.ball
      (fun q => (b q : ℂ)) (3 / 2 * X.radius) := hpt.2.1
  have hOrdX₂ : complexOrdinaryPart x₀ ∈ Metric.ball
      (fun q => (b q : ℂ)) (2 * X.radius) := by
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_ball.mp hOrd
    change dist (complexOrdinaryPart x₀) (fun q => (b q : ℂ)) < 2 * X.radius
    exact lt_of_lt_of_le hdist (by nlinarith [X.radius_pos])
  have hOrdY₂ : complexOrdinaryPart y ∈ Metric.ball
      (fun q => (b q : ℂ)) (2 * X.radius) := by
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_ball.mp hOrdY
    change dist (complexOrdinaryPart y) (fun q => (b q : ℂ)) < 2 * X.radius
    exact lt_of_lt_of_le hdist (by nlinarith [X.radius_pos])
  have hscaleDiff : ∀ l : Fin m, j ≤ l →
      ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ ≤ ε := by
    intro l hj
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
      hpt.2.2.2.2 l hj
  have hrowCoeff : ∀ l : Fin m,
      ‖(F.coefficient X.binNode l : ℂ) *
          (flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l)‖ ≤
        |F.coefficient X.binNode l| * ε := by
    intro l
    by_cases hzero : F.coefficient X.binNode l = 0
    · simp [hzero]
    · have hjl : j ≤ l := by
        by_contra hnot
        have hval : l.val < j.val := Fin.not_le.mp hnot
        exact hzero (X.bin_row_later l (by omega))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hscaleDiff l hjl) (abs_nonneg _)
  have hsumDiff : ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
      flagScales X.baseExtension y l) -
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension x₀ l‖ ≤ coeffSum * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ l : Fin m, ((F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension y l -
            (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l)‖
          ≤ ∑ l : Fin m, ‖(F.coefficient X.binNode l : ℂ) *
              flagScales X.baseExtension y l -
                (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l‖ :=
            norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |F.coefficient X.binNode l| * ε :=
            Finset.sum_le_sum fun l _ => by
              simpa [mul_sub] using hrowCoeff l
      _ = coeffSum * ε := by simp [coeffSum, Finset.sum_mul]
  have hbgDiff := hbg (complexOrdinaryPart x₀) (complexOrdinaryPart y) hOrdX₂ hOrdY₂ X.binNode
  have hordDiff : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ ‖y - x₀‖ := by
    calc
      ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ =
          ‖complexOrdinaryPart x₀ - complexOrdinaryPart y‖ := by rw [norm_sub_rev]
      _ ≤ ‖x₀ - y‖ := weightedFamilyBand_ordinaryPart_lipschitz y x₀
      _ = ‖y - x₀‖ := by rw [norm_sub_rev]
  have hyε : ‖y - x₀‖ ≤ ε := by
    exact le_trans hy.le (div_le_self hε.le hden)
  have hbgDiff' : ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
      X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lbg * ε := by
    exact le_trans hbgDiff (mul_le_mul_of_nonneg_left (le_trans hordDiff hyε) hLbg)
  have hcoeffsum : 0 ≤ coeffSum := by dsimp [coeffSum]; positivity
  have htotal : (coeffSum + Lbg) * ε ≤ Real.log 2 := by
    have hdenpos : 0 < coeffSum + Lbg + 1 := by positivity
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [ε]
    rw [show (coeffSum + Lbg) * (Real.log 2 / (coeffSum + Lbg + 1)) =
      (coeffSum + Lbg) * Real.log 2 / (coeffSum + Lbg + 1) by ring]
    apply (div_le_iff₀ (by positivity)).2
    have hsum : 0 ≤ coeffSum + Lbg := add_nonneg hcoeffsum hLbg
    nlinarith [hlog2pos]
  have hsplit :
      (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) =
        ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
        (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by abel
  rw [hsplit]
  calc
    ‖((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
      (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖
      ≤ ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l‖ +
        ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ := norm_add_le _ _
    _ ≤ coeffSum * ε + Lbg * ε := add_le_add hsumDiff hbgDiff'
    _ = (coeffSum + Lbg) * ε := by ring
    _ ≤ Real.log 2 := htotal


end WeightedFamilyBand

/-- Final bands, summed over the labels of `L`: one affine bound for all final labels of `L`, with constants
depending only on the smaller request. Source: `08-mixed.tex:664–675,1138–1183`. -/
private theorem weightedFamily_finalSum (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (L : PacketRequest m n k b) :
    ∃ Af Bf Cf : ℝ, 0 ≤ Af ∧ 0 ≤ Bf ∧ 0 ≤ Cf ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∀ i sign (j : Fin m) (α : Space j.val), (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          X.LabelFinal array sign j α →
          ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
          (Tf.test i).geometry.error.value z.re ≤ 1 →
          (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤ (Tf.test i).path.referenceLog j z.re) →
          0 ≤ (Tf.test i).path.referenceLog j z.re →
          logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
            Af + Bf * (((Tf.test i).geometry.determination sign j).scale j z).re +
              Cf * (Tf.test i).path.referenceLog j z.re := by
  classical
  have hF : ∀ (sign : Bool) (j : Fin m) (α : Space j.val), ∃ t : ℝ × ℝ × ℝ,
      0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧
      (X.LabelFinal array sign j α → ∀ (R : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∀ i, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
          (Tf.test i).geometry.error.value z.re ≤ 1 →
          (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤ (Tf.test i).path.referenceLog j z.re) →
          0 ≤ (Tf.test i).path.referenceLog j z.re →
          logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
            t.1 + t.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
              t.2.2 * (Tf.test i).path.referenceLog j z.re) := by
    intro sign j α
    by_cases hp : X.LabelFinal array sign j α
    · obtain ⟨Af, Bf, Cf, hA, hB, hC, h⟩ := weightedFamily_finalEstimate X array L sign j α hp
      exact ⟨(Af, Bf, Cf), hA, hB, hC, fun _ => h⟩
    · exact ⟨(0, 0, 0), le_rfl, le_rfl, le_rfl, fun h => absurd h hp⟩
  choose F hFnn1 hFnn2 hFnn3 hFspec using hF
  let G : Bool × PacketLabel m → ℝ × ℝ × ℝ := fun p =>
    if h : p.2.1.val < m then F p.1 ⟨p.2.1.val, h⟩ p.2.2 else (0, 0, 0)
  have hGnn : ∀ p, 0 ≤ (G p).1 ∧ 0 ≤ (G p).2.1 ∧ 0 ≤ (G p).2.2 := by
    intro p
    by_cases h : p.2.1.val < m
    · have hG : G p = F p.1 ⟨p.2.1.val, h⟩ p.2.2 := dif_pos h
      rw [hG]
      exact ⟨hFnn1 _ _ _, hFnn2 _ _ _, hFnn3 _ _ _⟩
    · have hG : G p = (0, 0, 0) := dif_neg h
      rw [hG]
      exact ⟨le_rfl, le_rfl, le_rfl⟩
  refine ⟨∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).1, ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.1, ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.2,
    Finset.sum_nonneg fun p _ => (hGnn p).1, Finset.sum_nonneg fun p _ => (hGnn p).2.1,
    Finset.sum_nonneg fun p _ => (hGnn p).2.2, ?_⟩
  intro R ι Tf Ev hjet hside hrooms hEv hL i sign j α hlabel hfinal w' hw z hz sampleMem herr hgap hu0
  have hGeq : G (sign, ⟨j.castSucc, α⟩) = F sign j α := dif_pos j.isLt
  have hσ0 : 0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans (abs_nonneg _) h.2
  have hb := hFspec sign j α hfinal R ι Tf Ev hjet hside hrooms hEv hL i hlabel w' hw z hz sampleMem
    herr hgap hu0
  have h1 : (F sign j α).1 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).1 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).1) (fun p _ => (hGnn p).1) hlabel
  have h2 : (F sign j α).2.1 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.1 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).2.1) (fun p _ => (hGnn p).2.1) hlabel
  have h3 : (F sign j α).2.2 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.2 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).2.2) (fun p _ => (hGnn p).2.2) hlabel
  refine le_trans hb ?_
  have e1 := mul_le_mul_of_nonneg_right h2 hσ0
  have e2 := mul_le_mul_of_nonneg_right h3 hu0
  linarith

/-- Raw jets of a weighted label after the leading node: on the room domain, the family's evaluation is the smooth
lift of the weighted value (on the weighted domain) for nonnegative charge, and zero otherwise. Source:
`08-mixed.tex:1138–1183`. -/
private theorem weightedFamily_weightedRawJet_eq (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hp : X.LabelWeighted array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    (∀ hν : 0 ≤ X.charge α,
      T.input z ∈ X.weightedDomain _ hν (bandStage X.binNode j.val) j.val ∧ ∀ w',
        (E.raw sign ⟨j.castSucc, α⟩).jet w' z =
          complexIndependentJet w'
            (X.weightedValue _ hν (bandStage X.binNode j.val) j.val j.isLt.le α) (T.input z)) ∧
    (¬ 0 ≤ X.charge α → ∀ w', (E.raw sign ⟨j.castSucc, α⟩).jet w' z = 0) := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign label := hlabel
  obtain ⟨hj0, hnotabsent, hlead, hbin⟩ := hp
  have hroot : label.1 ≠ 0 := by
    intro h
    exact hj0 (congrArg Fin.val h)
  have hlast : label.1 ≠ Fin.last m := by
    intro h
    have hv : j.val = m := by simpa [label] using congrArg Fin.val h
    omega
  have hge : ¬ label.1.val ≤ X.lead.val := by
    have hv : label.1.val = j.val := rfl
    have hlt : X.lead.val < j.val := Fin.lt_def.mp hlead
    omega
  have hbinLt : label.1.val < X.binLimit := by
    have hv : label.1.val = j.val := rfl
    omega
  have hrawPrefix : ((X.jet array).toCore X.nodes_pos).raw sign label =
      X.prefixRaw sign label := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign label = _
    unfold mixedRaw
    have hnotabsent' :
        ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label := by
      change ¬ labelAbsent (X.jet array).tree sign label
      exact hnotabsent
    rw [if_neg hroot, if_neg hnotabsent', dif_neg hlast]
  refine ⟨fun hν => ?_, fun hneg w' => ?_⟩
  · have hprefix : X.prefixRaw sign label =
        smoothLifted (FlagLift F) (n + k)
          (X.weightedDomain _ hν (bandStage X.binNode j.val) j.val)
          (X.weightedValue _ hν (bandStage X.binNode j.val) j.val j.isLt.le α)
          (X.isOpen_weightedDomain _ hν _ _)
          (X.contDiffOn_weightedValue _ hν _ _ _ _) := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hge, dif_pos hν, if_pos hbinLt]
      rfl
    have hraw := hrawPrefix.trans hprefix
    obtain ⟨W, r, _, hW, _, hlocal⟩ :=
      weightedFamily_locally_represented_of_eq hraw (E.raw sign label) z hdom
    have hlocalAt := hlocal z ⟨hW, hdom⟩
    refine ⟨?_, fun w' => ?_⟩
    · simpa [smoothLifted] using hlocalAt.1
    · simpa [smoothLifted] using hlocalAt.2 w'
  · have hprefix : X.prefixRaw sign label = zeroLifted (FlagLift F) (n + k) := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hge, dif_neg hneg]
    have hraw := hrawPrefix.trans hprefix
    obtain ⟨W, r, _, hW, _, hlocal⟩ :=
      weightedFamily_locally_represented_of_eq hraw (E.raw sign label) z hdom
    have hlocalAt := hlocal z ⟨hW, hdom⟩
    calc
      (E.raw sign label).jet w' z =
          complexIndependentJet w' ((zeroLifted (FlagLift F) (n + k)).value r) (T.input z) :=
        hlocalAt.2 w'
      _ = 0 := by
        simp only [zeroLifted]
        exact congrFun (weightedFamily_complexIndependentJet_const_zero w') (T.input z)

private theorem weightedFamilyBand_analyticOnNhd_weightLog
    (X : MixedWeightedChart word A) :
    AnalyticOnNhd ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode)
      {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
  intro y hy
  exact weightedFamilyBand_analyticAt_weightLog X y hy


private theorem weightedFamilyBand_continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

open scoped Topology in
private theorem weightedFamilyBand_isOpenBinAnnulus
    (X : MixedWeightedChart word A) (p : ℤ) : IsOpen (X.binAnnulus p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hOrd : {y : ComplexSpace (n + k) | complexOrdinaryPart y ∈ X.extension.domain} ∈ 𝓝 x :=
    (X.extension.domain_open.preimage weightedFamilyBand_continuous_complexOrdinaryPart).mem_nhds
      hx.1
  have hsc := weightedFamilyBand_analyticAt_flagScales X.extension x hx.1
  have hscaleAt : ContinuousAt (fun y : ComplexSpace (n + k) =>
      flagScales X.extension y X.binNode) x :=
    ((analyticAt_pi_iff.mp hsc) X.binNode).continuousAt
  have hmodAt : ContinuousAt (fun y : ComplexSpace (n + k) =>
      binModulus X.extension X.binNode y) x := by
    change ContinuousAt (fun y => ‖flagScales X.extension y X.binNode‖) x
    exact continuous_norm.continuousAt.comp hscaleAt
  have hBin : binOpen p ∈ 𝓝 (binModulus X.extension X.binNode x) :=
    isOpen_Ioo.mem_nhds hx.2
  have hPre := hmodAt.preimage_mem_nhds hBin
  filter_upwards [hOrd, hPre] with y hOrd hPre
  exact ⟨hOrd, hPre⟩


private theorem weightedFamilyBand_chartComparison_mem
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {e : RateExpression m × ℝ}
    (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, hj.trans hte.symm⟩


private def weightedFamilyBand_PolePremise
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (x₀ : ComplexSpace (n + k)) (delta : ℝ) : Prop :=
  (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j.val x₀) ∧
  poleRatioSector (X.poleInverseRadius ν hν)
    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x₀)) ∧
  (X.poleLattices ν hν j.val).Separated
    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x₀)) delta

private structure WeightedFamilyExtractionBounds
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) where
  C₀ : ℝ
  ε₀ : ℝ
  M : ℝ
  c : ℝ
  N : ℕ
  C₀_ge_one : 1 ≤ C₀
  ε₀_pos : 0 < ε₀
  M_nonneg : 0 ≤ M
  c_nonneg : 0 ≤ c
  estimate : ∀ (p : ℤ) (W s delta : ℝ), 1 ≤ W → 0 ≤ s → 0 < delta → delta ≤ 1 →
    ∀ x₀ ∈ (X.rawPres ν hν stage p).extractDomain j.val,
      binModulus X.extension X.binNode x₀ ∈ binRange p →
      (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
      (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
      (stage = false → weightedFamilyBand_PolePremise X ν hν j x₀ delta) →
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage p).extract j.val j.isLt.le α)
        (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta)) ∧
      ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta),
        ‖(X.rawPres ν hν stage p).extract j.val j.isLt.le α x‖ ≤
          M * W ^ N * delta⁻¹ ^ N * Real.exp (c * s)

private theorem weightedFamilyBand_restrict_extract_eq
    {E : FlagChartExtension D} (P : FlagPresentation E) (ρ : ℝ) (hρ : 0 < ρ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (P.restrictBall ρ hρ).extract j hj α = P.extract j hj α := by
  funext x
  have hpoint : ∀ x, (P.restrictBall ρ hρ).pointAt j x = P.pointAt j x := by
    intro y
    rfl
  have hshift : ∀ t x, (P.restrictBall ρ hρ).shifted j t x = P.shifted j t x := by
    intro t y
    rfl
  have hmatch : ∀ β, (P.restrictBall ρ hρ).Matches j hj α β = P.Matches j hj α β := by
    intro β
    rfl
  have hvalue : (P.restrictBall ρ hρ).value = P.value := rfl
  unfold FlagPresentation.extract
  apply finsum_congr
  intro β
  rw [hmatch β, hvalue, hpoint x]
  simp only [hshift]
  rfl

private theorem weightedFamilyBand_raw_extract_eq
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (p : ℤ) (j : Fin m) (α : Space j.val) :
    (X.rawPres ν hν stage p).extract j.val j.isLt.le α =
      (X.pres ν hν stage p).extract j.val j.isLt.le α := by
  exact weightedFamilyBand_restrict_extract_eq (X.pres ν hν stage p)
    X.radius X.radius_pos j.val j.isLt.le α

private theorem weightedFamilyBand_extractionBounds
    (X : MixedWeightedChart word A)
    (j : Fin m) (α : Space j.val) (hν : 0 ≤ X.charge α) (hlead : X.lead < j)
    (hbin : j.val < X.binLimit) :
    Nonempty (WeightedFamilyExtractionBounds X (X.charge α) hν
      (bandStage X.binNode j.val) j α) := by
  by_cases hmerom : j ≤ X.binNode
  · obtain ⟨C₀, ε₀, M, c, N, hC₀, hε₀, hM, hc, hball⟩ :=
      X.prefix_pole_ball j α hlead hmerom hν
    have hstage : bandStage X.binNode j.val = false := by
      simp [bandStage]
      omega
    rw [hstage]
    refine ⟨{
      C₀ := C₀
      ε₀ := ε₀
      M := M
      c := c
      N := N
      C₀_ge_one := hC₀
      ε₀_pos := hε₀
      M_nonneg := hM
      c_nonneg := hc
      estimate := ?_ }⟩
    intro p W s delta hW hs hδ hδ1 x₀ hx₀ hbinrange hscales hreal hPole
    obtain ⟨hreg, hsec, hsep⟩ := hPole rfl
    have hExtractEq : (X.rawPres (X.charge α) hν false p).extract j.val j.isLt.le α =
        ((X.basePres (X.charge α) hν).withRoomValue
          (X.room (X.charge α) hν false p) (X.room_open (X.charge α) hν false p)
          (X.value (X.charge α) hν false p) (X.value_analytic (X.charge α) hν false p)).extract
          j.val j.isLt.le α := by
      simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
        (weightedFamilyBand_raw_extract_eq X (X.charge α) hν false p j α)
    have hball' := hball p W s delta hW hs hδ hδ1 x₀ hx₀ hbinrange hscales hreal hreg hsec hsep
    refine ⟨?_, ?_⟩
    · rw [hExtractEq]
      exact hball'.1
    · intro x hx
      rw [hExtractEq]
      exact hball'.2 x hx
  · have hafter : X.binNode.val < j.val := Fin.not_le.mp hmerom
    obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
      X.prefix_ball j α hafter hbin hν
    have hstage : bandStage X.binNode j.val = true := by
      simp [bandStage]
      omega
    refine ⟨{
      C₀ := C₀
      ε₀ := ε₀
      M := M
      c := c
      N := 0
      C₀_ge_one := hC₀
      ε₀_pos := hε₀
      M_nonneg := hM
      c_nonneg := hc
      estimate := ?_ }⟩
    intro p W s delta hW hs hδ hδ1 x₀ hx₀ hbinrange hscales hreal hPole
    have hregular := hball p W s hW hs x₀ hx₀ hbinrange hscales hreal
    have hExtractEq :
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) p).extract j.val j.isLt.le α =
        ((X.basePres (X.charge α) hν).withRoomValue
          (X.room (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.room_open (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.value (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.value_analytic (X.charge α) hν (bandStage X.binNode j.val) p)).extract
          j.val j.isLt.le α := by
      simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
        (weightedFamilyBand_raw_extract_eq X (X.charge α) hν
          (bandStage X.binNode j.val) p j α)
    have hradius : poleCauchyRadius m 0 C₀ ε₀ c W s delta =
        ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) := by
      simp [poleCauchyRadius]
    refine ⟨?_, ?_⟩
    · rw [hExtractEq, hradius]
      exact hregular.1
    · intro x hx
      have hx' : x ∈ Metric.ball x₀
          (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)) := by
        simpa [hradius] using hx
      rw [hExtractEq]
      simpa [MixedWeightedChart.charge] using hregular.2 x hx'


private theorem weightedFamilyBand_smallRadius
    (N : ℕ) (C₀ ε₀ c W s delta Cpt εw : ℝ)
    (hC₀ : 1 ≤ C₀) (hε₀ : 0 < ε₀) (hc : 0 ≤ c)
    (hW : 1 ≤ W) (hs : 0 ≤ s) (hδ : 0 < delta) (hδ1 : delta ≤ 1)
    (hCpt : 1 ≤ Cpt) (hεw : 0 < εw) :
    let ρ₀ : ℝ := min 1 (min ε₀ εw) / 2
    let r : ℝ := ρ₀ * delta ^ N * Real.exp (-(c * s)) /
      (C₀ * Cpt * W) ^ (m + 1 + N)
    0 < r ∧ r ≤ 1 ∧
      r ≤ poleCauchyRadius m N C₀ ε₀ c W s delta ∧
      r ≤ εw / (Cpt * W) ^ (m + 1) := by
  dsimp
  let ρ₀ : ℝ := min 1 (min ε₀ εw) / 2
  let r : ℝ := ρ₀ * delta ^ N * Real.exp (-(c * s)) /
    (C₀ * Cpt * W) ^ (m + 1 + N)
  have hρpos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hρ1 : ρ₀ ≤ 1 := by
    dsimp [ρ₀]
    have hmin : min 1 (min ε₀ εw) ≤ 1 := min_le_left _ _
    nlinarith
  have hρε₀ : ρ₀ ≤ ε₀ := by
    dsimp [ρ₀]
    have hmin : min 1 (min ε₀ εw) ≤ min ε₀ εw := min_le_right _ _
    have hmin' : min ε₀ εw ≤ ε₀ := min_le_left _ _
    have hinner : 0 ≤ min ε₀ εw := le_min hε₀.le hεw.le
    have hnonneg : 0 ≤ min 1 (min ε₀ εw) := le_min (by norm_num) hinner
    nlinarith
  have hρεw : ρ₀ ≤ εw := by
    dsimp [ρ₀]
    have hmin : min 1 (min ε₀ εw) ≤ min ε₀ εw := min_le_right _ _
    have hmin' : min ε₀ εw ≤ εw := min_le_right _ _
    have hinner : 0 ≤ min ε₀ εw := le_min hε₀.le hεw.le
    have hnonneg : 0 ≤ min 1 (min ε₀ εw) := le_min (by norm_num) hinner
    nlinarith
  have hpowδ : delta ^ N ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hexp : Real.exp (-(c * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have h := mul_nonneg hc hs; nlinarith)
  have hnum0 : 0 ≤ ρ₀ * delta ^ N * Real.exp (-(c * s)) := by positivity
  have hnum1 : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤ 1 := by
    have hfirst : ρ₀ * delta ^ N ≤ 1 := by nlinarith [hρ1, hpowδ]
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hfirst
  have hbase : 1 ≤ C₀ * Cpt * W := by
    calc
      (1 : ℝ) ≤ C₀ := hC₀
      _ ≤ C₀ * Cpt := le_mul_of_one_le_right (by positivity) hCpt
      _ ≤ C₀ * Cpt * W := le_mul_of_one_le_right (by positivity) hW
  have hden : 0 < (C₀ * Cpt * W) ^ (m + 1 + N) := pow_pos (by positivity) _
  have hden1 : 1 ≤ (C₀ * Cpt * W) ^ (m + 1 + N) := one_le_pow₀ hbase
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one hden).2 (hnum1.trans hden1)
  have hdenPrefix : (C₀ * W) ^ (m + 1 + N) ≤
      (C₀ * Cpt * W) ^ (m + 1 + N) :=
    pow_le_pow_left₀ (by positivity)
      (calc
        C₀ * W ≤ Cpt * (C₀ * W) := le_mul_of_one_le_left (by positivity) hCpt
        _ = C₀ * Cpt * W := by ring) _
  have hnumPrefix : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤
      ε₀ * delta ^ N * Real.exp (-(c * s)) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρε₀ (by positivity)) (by positivity)
  have hrPrefix : r ≤
      ε₀ * delta ^ N * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1 + N) := by
    dsimp [r]
    exact (div_le_div_of_nonneg_right hnumPrefix (pow_nonneg (by positivity) _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenPrefix)
  have hdenWeight : (Cpt * W) ^ (m + 1) ≤
      (C₀ * Cpt * W) ^ (m + 1 + N) := by
    calc
      (Cpt * W) ^ (m + 1) ≤ (C₀ * Cpt * W) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity)
          (calc
            Cpt * W ≤ C₀ * (Cpt * W) := le_mul_of_one_le_left (by positivity) hC₀
            _ = C₀ * Cpt * W := by ring) _
      _ ≤ (C₀ * Cpt * W) ^ (m + 1 + N) := by
        exact pow_le_pow_right₀ hbase (Nat.le_add_right _ _)
  have hnumWeight : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤ εw := by
    have hfactor : delta ^ N * Real.exp (-(c * s)) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hexp).trans hpowδ
    calc
      ρ₀ * delta ^ N * Real.exp (-(c * s)) = ρ₀ * (delta ^ N * Real.exp (-(c * s))) := by ring
      _ ≤ ρ₀ := mul_le_of_le_one_right hρpos.le hfactor
      _ ≤ εw := hρεw
  have hrWeight : r ≤ εw / (Cpt * W) ^ (m + 1) := by
    dsimp [r]
    exact (div_le_div_of_nonneg_right hnumWeight (pow_nonneg (by positivity) _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenWeight)
  exact ⟨hrpos, hr1, by simpa [poleCauchyRadius] using hrPrefix, hrWeight⟩

private theorem weightedFamilyBand_logPlusNorm_le_of_norm_le_exp
    {z : ℂ} {A : ℝ} (hA : 0 ≤ A) (hz : ‖z‖ ≤ Real.exp A) :
    logPlusNorm z ≤ A := by
  have hmax : max 1 ‖z‖ ≤ Real.exp A := by
    apply max_le
    · simpa using (Real.exp_le_exp.mpr hA)
    · exact hz
  unfold logPlusNorm
  exact (Real.log_le_log (by positivity) hmax).trans_eq (by rw [Real.log_exp])

private theorem weightedFamilyBand_logInv_smallRadius
    {L c s ρ delta C₀ Cpt W : ℝ} {Q D : ℕ} {r : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hδ : 0 < delta) (hC₀ : 0 < C₀) (hCpt : 0 < Cpt) (hW : 0 < W)
    (hWeq : W = Real.exp (L + 1))
    (hr : r = ρ * delta ^ Q * Real.exp (-(c * s)) / (C₀ * Cpt * W) ^ D) :
    Real.log r⁻¹ = -Real.log ρ + (Q : ℝ) * Real.log delta⁻¹ + c * s +
      (D : ℝ) * (Real.log C₀ + Real.log Cpt + L + 1) := by
  rw [hr, Real.log_inv]
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_pow]
  rw [show C₀ * Cpt * W = C₀ * (Cpt * W) by ring]
  rw [Real.log_mul hC₀.ne' (mul_ne_zero hCpt.ne' hW.ne')]
  rw [Real.log_mul hCpt.ne' hW.ne', hWeq, Real.log_exp]
  rw [show ρ * delta ^ Q * Real.exp (-(c * s)) =
    ρ * (delta ^ Q * Real.exp (-(c * s))) by ring]
  rw [Real.log_mul hρ.ne' (by positivity)]
  rw [Real.log_mul (pow_ne_zero Q hδ.ne') (Real.exp_pos (-(c * s))).ne']
  rw [Real.log_pow, Real.log_exp]
  rw [Real.log_inv]
  push_cast
  ring


set_option maxHeartbeats 1600000 in
private theorem weightedFamilyBand_pointEstimate
    (X : MixedWeightedChart word A) (j : Fin m) (α : Space j.val)
    (hν : 0 ≤ X.charge α) (hlead : X.lead < j) (hbin : j.val < X.binLimit) (J : ℕ) :
    ∃ A₀ Bs Cu Dd : ℝ, 0 ≤ A₀ ∧ 0 ≤ Bs ∧ 0 ≤ Cu ∧ 0 ≤ Dd ∧
      ∀ (x₀ : ComplexSpace (n + k)) (L s delta : ℝ),
        0 ≤ L → 0 ≤ s → 0 < delta → delta ≤ 1 →
        x₀ ∈ X.weightedDomain (X.charge α) hν (bandStage X.binNode j.val) j.val →
        (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ Real.exp (L + 1)) →
        (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
        (bandStage X.binNode j.val = false →
          weightedFamilyBand_PolePremise X (X.charge α) hν j x₀ delta) →
        ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
        logPlusNorm (complexIndependentJet v
          (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val)
            j.val j.isLt.le α) x₀) ≤ A₀ + Bs * s + Cu * L + Dd * Real.log delta⁻¹ := by
  classical
  let EB := Classical.choice (weightedFamilyBand_extractionBounds X j α hν hlead hbin)
  let B := Classical.choose (weightedFamilyBand_uniformJetProductBound X J)
  let Cw := Classical.choose (weightedFamilyBand_uniformWeightJetBound X J)
  have hB : 0 ≤ B := (Classical.choose_spec (weightedFamilyBand_uniformJetProductBound X J)).1
  have hCw : 0 ≤ Cw := (Classical.choose_spec (weightedFamilyBand_uniformWeightJetBound X J)).1
  obtain ⟨Cweight, εweight, hCweight, hεweight, hεweight1, hweightOsc⟩ :=
    weightedFamilyBand_weightLog_oscillation X j hbin
  obtain ⟨Cmotion, hCmotion, hmotion⟩ := X.point_motion
  let Cpt : ℝ := max Cweight Cmotion
  have hCpt : 1 ≤ Cpt := le_trans hCweight (le_max_left _ _)
  let ρ₀ : ℝ := min 1 (min EB.ε₀ εweight) / 2
  have hρpos : 0 < ρ₀ := by
    dsimp [ρ₀]
    exact div_pos (lt_min one_pos (lt_min EB.ε₀_pos hεweight)) (by norm_num)
  have hρ1 : ρ₀ ≤ 1 := by
    dsimp [ρ₀]
    have hmin := min_le_left 1 (min EB.ε₀ εweight)
    nlinarith
  have hρε₀ : ρ₀ ≤ EB.ε₀ := by
    dsimp [ρ₀]
    have hmin := min_le_right 1 (min EB.ε₀ εweight)
    have hmin' := min_le_left EB.ε₀ εweight
    nlinarith [EB.ε₀_pos.le, hεweight.le]
  have hρεweight : ρ₀ ≤ εweight := by
    dsimp [ρ₀]
    have hmin := min_le_right 1 (min EB.ε₀ εweight)
    have hmin' := min_le_right EB.ε₀ εweight
    nlinarith [EB.ε₀_pos.le, hεweight.le]
  let Jℝ : ℝ := (J : ℝ)
  let Qℝ : ℝ := (EB.N : ℝ)
  let Dnat : ℕ := m + 1 + EB.N
  let Dℝ : ℝ := (Dnat : ℝ)
  let cL : ℝ := Qℝ + 2 * Jℝ * Dℝ
  let cDelta : ℝ := Qℝ + 2 * Jℝ * Qℝ
  let cScale : ℝ := EB.c * (1 + 2 * Jℝ)
  let Cfirst : ℝ := max 1 (3 * B * Cw * max 1 EB.M)
  let A₀ : ℝ := Real.log Cfirst + Jℝ * Real.log (Jℝ + 1) +
    2 * Jℝ * (-Real.log ρ₀ + Dℝ * (Real.log EB.C₀ + Real.log Cpt)) + cL
  have hCfirst1 : 1 ≤ Cfirst := le_max_left _ _
  have hlogCfirst : 0 ≤ Real.log Cfirst := Real.log_nonneg hCfirst1
  have hJbase : 1 ≤ Jℝ + 1 := by
    dsimp [Jℝ]
    have hNat : (1 : ℕ) ≤ J + 1 := by omega
    exact_mod_cast hNat
  have hlogJ : 0 ≤ Real.log (Jℝ + 1) := Real.log_nonneg hJbase
  have hlogRho : 0 ≤ -Real.log ρ₀ := by
    have h := Real.log_nonpos hρpos.le hρ1
    linarith
  have hlogC₀ : 0 ≤ Real.log EB.C₀ := Real.log_nonneg EB.C₀_ge_one
  have hlogCpt : 0 ≤ Real.log Cpt := Real.log_nonneg hCpt
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    have hinner : 0 ≤ Real.log EB.C₀ + Real.log Cpt := by linarith
    have hprod : 0 ≤ Dℝ * (Real.log EB.C₀ + Real.log Cpt) :=
      mul_nonneg (by positivity) hinner
    positivity
  have hcL : 0 ≤ cL := by dsimp [cL, Qℝ, Jℝ, Dℝ]; positivity
  have hcDelta : 0 ≤ cDelta := by dsimp [cDelta, Qℝ, Jℝ]; positivity
  have hcScale : 0 ≤ cScale := by
    dsimp [cScale, Jℝ]
    exact mul_nonneg EB.c_nonneg (by positivity)
  refine ⟨A₀, cScale, cL, cDelta, hA₀, hcScale, hcL, hcDelta, ?_⟩
  intro x₀ L s delta hL hs hδ hδ1 hweighted hscaleBounds hrealBounds hPole v hv
  let W : ℝ := Real.exp (L + 1)
  have hWeq : W = Real.exp (L + 1) := rfl
  have hW : 1 ≤ W := by
    dsimp [W]
    exact Real.one_le_exp (by linarith)
  have hscaleExt : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W := by
    intro l hjl
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
      hscaleBounds l hjl
  rcases Set.mem_iUnion.mp hweighted with ⟨p, hp⟩
  rcases hp with ⟨hpABC, hExtractPlus⟩
  rcases hpABC with ⟨hpAB, hExtractZero⟩
  rcases hpAB with ⟨hAnnulus, hExtractMinus⟩
  have hOrd₀ : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius := by
    have hOrd : complexOrdinaryPart x₀ ∈
        X.baseExtension.domain ∩ Metric.ball (complexify b) X.radius := by
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using hAnnulus.1
    change dist (complexOrdinaryPart x₀) (complexify b) < X.radius
    exact hOrd.2
  let r : ℝ := ρ₀ * delta ^ EB.N * Real.exp (-(EB.c * s)) /
    (EB.C₀ * Cpt * W) ^ Dnat
  have hradius := weightedFamilyBand_smallRadius (m := m)
    EB.N EB.C₀ EB.ε₀ EB.c W s delta Cpt εweight
    EB.C₀_ge_one EB.ε₀_pos EB.c_nonneg hW hs hδ hδ1 hCpt hεweight
  have hradius' : 0 < r ∧ r ≤ 1 ∧
      r ≤ poleCauchyRadius m EB.N EB.C₀ EB.ε₀ EB.c W s delta ∧
      r ≤ εweight / (Cpt * W) ^ (m + 1) := by
    simpa [r, ρ₀, Dnat] using hradius
  rcases hradius' with ⟨hr, hr1, hrPole, hrWeight⟩
  have hrWeightMotion : r ≤ εweight / (Cmotion * W) ^ (m + 1) := by
    have hbase : Cmotion * W ≤ Cpt * W :=
      mul_le_mul_of_nonneg_right (le_max_right Cweight Cmotion) (by linarith)
    have hden : (Cmotion * W) ^ (m + 1) ≤ (Cpt * W) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hbase _
    exact le_trans hrWeight
      (div_le_div_of_nonneg_left hεweight.le (by positivity) hden)
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hga : AnalyticOnNhd ℂ g (Metric.ball x₀ r) := by
    apply (weightedFamilyBand_analyticOnNhd_weightLog X).mono
    intro y hy
    have hdist : ‖y - x₀‖ < εweight / (Cmotion * W) ^ (m + 1) := by
      have hd := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hd
      exact lt_of_lt_of_le hd hrWeightMotion
    have hmove := hmotion j W εweight hW hεweight hεweight1 x₀ y hOrd₀ hscaleExt hdist
    exact hmove.1.1.1.1
  have hmod : ∀ y ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode y = Real.exp (g y).re := by
    intro y hy
    simpa [g] using weightedFamilyBand_binModulus_eq_exp X y
  have hosc : ∀ y ∈ Metric.ball x₀ r, ‖g y - g x₀‖ ≤ Real.log 2 := by
    intro y hy
    have hdist : ‖y - x₀‖ < εweight / (Cweight * W) ^ (m + 1) := by
      have hd := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hd
      have hbase : Cweight * W ≤ Cpt * W :=
        mul_le_mul_of_nonneg_right (le_max_left Cweight Cmotion) (by linarith)
      have hden : (Cweight * W) ^ (m + 1) ≤ (Cpt * W) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) hbase _
      have hrOsc : r ≤ εweight / (Cweight * W) ^ (m + 1) :=
        le_trans hrWeight (div_le_div_of_nonneg_left hεweight.le (by positivity) hden)
      exact lt_of_lt_of_le hd hrOsc
    exact hweightOsc x₀ W hW hOrd₀ hscaleBounds y hdist
  let U : Set (ComplexSpace (n + k)) := Metric.ball x₀ r ∩ X.binAnnulus p
  have hU : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball.inter (weightedFamilyBand_isOpenBinAnnulus X p)
  have hx₀U : x₀ ∈ U := ⟨Metric.mem_ball_self hr, hAnnulus⟩
  have hUball : U ⊆ Metric.ball x₀ r := inter_subset_left
  have hBinU : U ⊆ X.binAnnulus p := inter_subset_right
  let Mext : ℝ := EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)
  have hMext : 0 ≤ Mext := by
    dsimp [Mext]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg EB.M_nonneg (pow_nonneg (by linarith) _))
        (pow_nonneg (inv_nonneg.mpr hδ.le) _))
      (Real.exp_nonneg _)
  have hExtractAnaBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ
        ((X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extract
          j.val j.isLt.le α) (Metric.ball x₀ r) := by
    intro q hq
    have hqeq : q = p - 1 ∨ q = p ∨ q = p + 1 := by simpa using hq
    have hqDomain : x₀ ∈
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact hExtractMinus
      · subst q
        exact hExtractZero
      · subst q
        exact hExtractPlus
    have hqRange : binModulus X.extension X.binNode x₀ ∈ binRange q := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p - 1) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p + 1) (by omega) hAnnulus.2
    have hprefix := EB.estimate q W s delta hW hs hδ hδ1 x₀ hqDomain hqRange
      hscaleBounds hrealBounds hPole
    exact hprefix.1.mono (Metric.ball_subset_ball hrPole)
  have hExtractBoundBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ y ∈ Metric.ball x₀ r,
        ‖(X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extract
          j.val j.isLt.le α y‖ ≤ Mext := by
    intro q hq y hy
    have hqeq : q = p - 1 ∨ q = p ∨ q = p + 1 := by simpa using hq
    have hqDomain : x₀ ∈
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact hExtractMinus
      · subst q
        exact hExtractZero
      · subst q
        exact hExtractPlus
    have hqRange : binModulus X.extension X.binNode x₀ ∈ binRange q := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p - 1) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p + 1) (by omega) hAnnulus.2
    have hprefix := EB.estimate q W s delta hW hs hδ hδ1 x₀ hqDomain hqRange
      hscaleBounds hrealBounds hPole
    have hy' : y ∈ Metric.ball x₀
        (poleCauchyRadius m EB.N EB.C₀ EB.ε₀ EB.c W s delta) :=
      Metric.ball_subset_ball hrPole hy
    simpa [Mext] using hprefix.2 y hy'
  have hValueBound := weightedFamilyBand_weightedValueCauchyBound X (X.charge α) hν
    (bandStage X.binNode j.val) j α p x₀ J r hr hr1 U hU hx₀U hUball hBinU
    hExtractAnaBall Mext hExtractBoundBall hMext g hga hmod hosc
  have hValueNorm := hValueBound v hv
  have hNormExp :
      ‖complexIndependentJet v
        (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤
        Real.exp (A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹) := by
    let Mbar : ℝ := max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)
    let Pprod : ℝ := Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N *
      Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J)
    have hδinv' : 1 ≤ delta⁻¹ := (one_le_inv₀ hδ).2 hδ1
    have hJpow1 : 1 ≤ (Jℝ + 1) ^ J := one_le_pow₀ hJbase
    have hWpow1 : 1 ≤ W ^ EB.N := one_le_pow₀ hW
    have hδpow1 : 1 ≤ delta⁻¹ ^ EB.N := one_le_pow₀ hδinv'
    have hscaleExp1 : 1 ≤ Real.exp (EB.c * s) := Real.one_le_exp (mul_nonneg EB.c_nonneg hs)
    have hrInv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
    have hrInvPow1 : 1 ≤ (r⁻¹) ^ (2 * J) := one_le_pow₀ hrInv1
    have hPprod1 : 1 ≤ Pprod := by
      dsimp [Pprod]
      calc
        (1 : ℝ) ≤ Cfirst := hCfirst1
        _ ≤ Cfirst * (Jℝ + 1) ^ J := le_mul_of_one_le_right (by positivity) hJpow1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N :=
          le_mul_of_one_le_right (by positivity) hWpow1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N :=
          le_mul_of_one_le_right (by positivity) hδpow1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) :=
          le_mul_of_one_le_right (by positivity) hscaleExp1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N *
              Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J) :=
          le_mul_of_one_le_right (by positivity) hrInvPow1
    have hMbar1 : 1 ≤ Mbar := by
      dsimp [Mbar]
      calc
        (1 : ℝ) ≤ max 1 EB.M := le_max_left _ _
        _ ≤ max 1 EB.M * W ^ EB.N := le_mul_of_one_le_right (by positivity) hWpow1
        _ ≤ max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N :=
          le_mul_of_one_le_right (by positivity) hδpow1
        _ ≤ max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) :=
          le_mul_of_one_le_right (by positivity) hscaleExp1
    have hMextLe : Mext ≤ Mbar := by
      dsimp [Mext, Mbar]
      calc
        EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) =
            EB.M * (W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)) := by ring
        _ ≤ max 1 EB.M * (W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 EB.M) (by positivity)
        _ = max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) := by ring
    have hMextMax : max 1 Mext ≤ Mbar := max_le hMbar1 hMextLe
    let Qjet : ℝ := ((Jℝ + 1) / r) ^ J
    have hNormProduct :
        ‖complexIndependentJet v
          (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤
          Pprod := by
      have hNormMbar :
          ‖complexIndependentJet v
            (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤
            3 * B * (Cw / r ^ J) * (Mbar * Qjet) := by
        have hQjet : 0 ≤ Qjet := by dsimp [Qjet]; positivity
        have hinner : max 1 Mext * Qjet ≤ Mbar * Qjet :=
          mul_le_mul_of_nonneg_right hMextMax hQjet
        exact hValueNorm.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
      have hpowMerge : (r⁻¹) ^ J * (r⁻¹) ^ J = (r⁻¹) ^ (2 * J) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        _ ≤ 3 * B * (Cw / r ^ J) * (Mbar * Qjet) := hNormMbar
        _ = (3 * B * Cw * max 1 EB.M) * (Jℝ + 1) ^ J * W ^ EB.N *
            delta⁻¹ ^ EB.N * Real.exp (EB.c * s) * ((r⁻¹) ^ J * (r⁻¹) ^ J) := by
          dsimp [Mbar, Mext, Jℝ, Qjet]
          simp only [div_eq_mul_inv, div_pow, inv_pow, mul_pow]
          ring
        _ = (3 * B * Cw * max 1 EB.M) * (Jℝ + 1) ^ J * W ^ EB.N *
            delta⁻¹ ^ EB.N * Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J) := by
          rw [hpowMerge]
        _ ≤ Pprod := by
          have hrest : 0 ≤ (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N *
              Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J) := by positivity
          have hmul := mul_le_mul_of_nonneg_right
            (le_max_right 1 (3 * B * Cw * max 1 EB.M)) hrest
          simpa only [Pprod, Cfirst, mul_assoc] using hmul
    have hrEq : r = ρ₀ * delta ^ EB.N * Real.exp (-(EB.c * s)) /
        (EB.C₀ * Cpt * W) ^ (m + 1 + EB.N) := by
      dsimp [r, Dnat]
    have hlogRadius := weightedFamilyBand_logInv_smallRadius (Q := EB.N) (D := Dnat)
      hL EB.c_nonneg hs hρpos hδ
      (lt_of_lt_of_le zero_lt_one EB.C₀_ge_one)
      (lt_of_lt_of_le zero_lt_one hCpt) (lt_of_lt_of_le zero_lt_one hW) hWeq hrEq
    have hlogPprod : Real.log Pprod = A₀ + cL * L + cScale * s +
        cDelta * Real.log delta⁻¹ := by
      dsimp [Pprod]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
      rw [Real.log_exp, hlogRadius]
      dsimp [A₀, cL, cScale, cDelta, Jℝ, Qℝ, Dℝ] at *
      push_cast
      ring
    have hPpos : 0 < Pprod := lt_of_lt_of_le zero_lt_one hPprod1
    have hPexp : Pprod = Real.exp (A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹) := by
      rw [← Real.exp_log hPpos, hlogPprod]
    exact hNormProduct.trans_eq hPexp
  have hδinv : 1 ≤ delta⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hA_nonneg : 0 ≤ A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹ := by
    have hδlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hδinv
    positivity
  have hlogValue := weightedFamilyBand_logPlusNorm_le_of_norm_le_exp hA_nonneg hNormExp
  convert hlogValue using 1 <;> ring

private theorem weightedFamilyBand_margin
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (j : Fin m) (α : Space j.val) (hν : 0 ≤ X.charge α) (hlead : X.lead < j) :
    ∃ Ka : ℝ, 0 ≤ Ka ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ i sign z, z ∈ ((Tf.test i).geometry.room sign j).domain →
            H.Ready (Tf.test i).path z.re →
            (Tf.test i).input z ∈
              X.weightedDomain (X.charge α) hν (bandStage X.binNode j.val) j.val →
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
              (bandStage X.binNode j.val = false →
                weightedFamilyBand_PolePremise X (X.charge α) hν j ((Tf.test i).input z) delta) ∧
              Real.log delta⁻¹ ≤ Ka * (((Tf.test i).geometry.determination sign j).scale j z).re +
                Ka * (Tf.test i).path.enteringExceptional j ∧
              (z ∈ ((Tf.test i).geometry.room sign j).fringe →
                Real.log delta⁻¹ ≤ Ka * (((Tf.test i).geometry.determination sign j).scale j z).re) := by
  classical
  by_cases hmerom : j ≤ X.binNode
  · obtain ⟨Ka, hKa, hfamily⟩ := X.pole_family (X.charge α) hν j hlead hmerom
    refine ⟨Ka, hKa, ?_⟩
    intro R ι Tf Ev hjet hside hrooms hEv
    obtain ⟨M, pw, εm, hcontrolled⟩ := X.family_chartControlled array Tf hjet Ev hEv
    let floor : ℝ := max Tf.anchorFloor Tf.startFloor
    obtain ⟨H, hHchart, hH⟩ := hfamily R hside M pw εm floor
    refine ⟨H, fun e he => weightedFamilyBand_chartComparison_mem Tf (hHchart e he), ?_⟩
    intro i sign z hz hready hweighted
    have hstage : bandStage X.binNode j.val = false := by
      simp [bandStage]
      omega
    have hweightedFalse : (Tf.test i).input z ∈
        X.weightedDomain (X.charge α) hν false j.val := by
      simpa [hstage] using hweighted
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hweightedFalse
    have hrawDomain : ∃ p : ℤ, (Tf.test i).input z ∈
        (((X.basePres (X.charge α) hν).withRoomValue
          (X.room (X.charge α) hν false p) (X.room_open (X.charge α) hν false p)
          (X.value (X.charge α) hν false p) (X.value_analytic (X.charge α) hν false p)).restrictBall
            X.radius X.radius_pos).extractDomain j.val := ⟨p, hp.1.2⟩
    have hanchor : -floor ≤ (Tf.test i).path.anchor :=
      (neg_le_neg (le_max_left Tf.anchorFloor Tf.startFloor)).trans (Tf.anchor_floor i)
    have hstarts : ∀ sign (l : Fin m), 0 < l.val →
        (Tf.test i).path.anchor - floor ≤ ((Tf.test i).geometry.room sign l).start := by
      intro sign l hl
      exact (sub_le_sub_left (le_max_right Tf.anchorFloor Tf.startFloor) _).trans
        (Tf.start_floor i sign l hl)
    obtain ⟨hreg, hsec, delta, hδ, hδ1, hsep, hlog, hfringe⟩ :=
      hH (Tf.test i) (hcontrolled i) (Tf.free_rules i) hanchor hstarts sign z hz hready
        (hrooms i) hrawDomain
    exact ⟨delta, hδ, hδ1, fun _ => ⟨hreg, hsec, hsep⟩, hlog, hfringe⟩
  · refine ⟨0, le_rfl, ?_⟩
    intro R ι Tf Ev hjet hside hrooms hEv
    refine ⟨⟨[]⟩, by simp, ?_⟩
    intro i sign z hz hready hweighted
    refine ⟨1, by norm_num, le_rfl, ?_, by simp, by simp⟩
    intro hfalse
    have hafter : X.binNode.val < j.val := Fin.not_le.mp hmerom
    simp [bandStage, hafter] at hfalse

private theorem weightedFamily_weightedEstimate (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hp : X.LabelWeighted array sign j α) :
    ∃ Aw Bw Cw Dw : ℝ, 0 ≤ Aw ∧ 0 ≤ Bw ∧ 0 ≤ Cw ∧ 0 ≤ Dw ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ i, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
            ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            H.Ready (Tf.test i).path z.re →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤ (Tf.test i).path.referenceLog j z.re) →
            0 ≤ (Tf.test i).path.referenceLog j z.re →
            (logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              Aw + Bw * (((Tf.test i).geometry.determination sign j).scale j z).re +
                Cw * (Tf.test i).path.referenceLog j z.re + Dw * (Tf.test i).path.enteringExceptional j) ∧
            (z ∈ ((Tf.test i).geometry.room sign j).fringe →
              logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
                Aw + Bw * (((Tf.test i).geometry.determination sign j).scale j z).re +
                  Cw * (Tf.test i).path.referenceLog j z.re) := by
  classical
  by_cases hν : 0 ≤ X.charge α
  · obtain ⟨A₀, Bs, Cu, Dd, hA₀, hBs, hCu, hDd, hpoint⟩ :=
      weightedFamilyBand_pointEstimate X j α hν hp.2.2.1 hp.2.2.2 (L.derivatives.sup List.length)
    obtain ⟨Ka, hKa, hmargin⟩ := weightedFamilyBand_margin X array j α hν hp.2.2.1
    refine ⟨A₀, Bs + Dd * Ka, Cu, Dd * Ka, hA₀,
      add_nonneg hBs (mul_nonneg hDd hKa), hCu, mul_nonneg hDd hKa, ?_⟩
    intro R ι Tf Ev hjet hside hrooms hEv hL
    obtain ⟨H, hH, hmarginPoint⟩ := hmargin R ι Tf Ev hjet hside hrooms hEv
    refine ⟨H, hH, ?_⟩
    intro i hlabel v hv z hz sampleMem hready herr hgap hu0
    have hzdom := BandRoom.belowSide_subset_domain _ hz
    obtain ⟨hweighted, hraw⟩ :=
      (weightedFamily_weightedRawJet_eq X array (Ev i) sampleMem hp hzdom).1 hν
    obtain ⟨delta, hδ, hδ1, hPole, hlog, hfringe⟩ :=
      hmarginPoint i sign z hzdom hready hweighted
    have hσ0 : 0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
      have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
      exact le_trans (abs_nonneg _) h.2
    have hscales : ∀ l, j ≤ l → ‖flagScales X.baseExtension ((Tf.test i).input z) l‖ ≤
        Real.exp ((Tf.test i).path.referenceLog j z.re + 1) := by
      intro l hjl
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
        (weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap l hjl).1
    have hreals : ∀ l, j ≤ l → |(flagScales X.baseExtension ((Tf.test i).input z) l).re| ≤
        (((Tf.test i).geometry.determination sign j).scale j z).re := by
      intro l hjl
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
        (weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap l hjl).2
    have hb := hpoint ((Tf.test i).input z) ((Tf.test i).path.referenceLog j z.re)
      ((((Tf.test i).geometry.determination sign j).scale j z).re) delta hu0 hσ0 hδ hδ1
      hweighted hscales hreals hPole v (Finset.le_sup (f := List.length) hv)
    rw [← hraw v] at hb
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlog hDd]
    · intro hzfringe
      nlinarith [mul_le_mul_of_nonneg_left (hfringe hzfringe) hDd]
  · refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
    intro R ι Tf Ev hjet hside hrooms hEv hL
    refine ⟨⟨[]⟩, by simp, ?_⟩
    intro i hlabel v hv z hz sampleMem hready herr hgap hu0
    have hzero := (weightedFamily_weightedRawJet_eq X array (Ev i) sampleMem hp
      (BandRoom.belowSide_subset_domain _ hz)).2 hν v
    simp [hzero, logPlusNorm]

/-- Weighted bins after the leading node: on every controlled family, for a threshold whose comparisons are
comparisons of the family, the raw jets of weighted labels are bounded by an affine function of the band scale,
reference logarithm and entering exceptional constant, with constants depending only on the smaller request.
On the fringe the bound omits the exceptional constant. The pole bins use
`X.pole_family` with `X.family_chartControlled`; the bins without poles use `prefix_ball`.
Source: `08-mixed.tex:553–675,1138–1183`; `04-calculus.tex:46–60`. -/
private theorem weightedFamily_weightedSum (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b) :
    ∃ Aw Bw Cw Dw : ℝ, 0 ≤ Aw ∧ 0 ≤ Bw ∧ 0 ≤ Cw ∧ 0 ≤ Dw ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ i sign (j : Fin m) (α : Space j.val), (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
            X.LabelWeighted array sign j α →
            ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            H.Ready (Tf.test i).path z.re →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤ (Tf.test i).path.referenceLog j z.re) →
            0 ≤ (Tf.test i).path.referenceLog j z.re →
            (logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              Aw + Bw * (((Tf.test i).geometry.determination sign j).scale j z).re +
                Cw * (Tf.test i).path.referenceLog j z.re + Dw * (Tf.test i).path.enteringExceptional j) ∧
            (z ∈ ((Tf.test i).geometry.room sign j).fringe →
              logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
                Aw + Bw * (((Tf.test i).geometry.determination sign j).scale j z).re +
                  Cw * (Tf.test i).path.referenceLog j z.re) := by
  classical
  have hF : ∀ (sign : Bool) (j : Fin m) (α : Space j.val), ∃ t : ℝ × ℝ × ℝ × ℝ,
      0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2.1 ∧ 0 ≤ t.2.2.2 ∧
      (X.LabelWeighted array sign j α →
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ i, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
            ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            H.Ready (Tf.test i).path z.re →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤ (Tf.test i).path.referenceLog j z.re) →
            0 ≤ (Tf.test i).path.referenceLog j z.re →
            (logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              t.1 + t.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
                t.2.2.1 * (Tf.test i).path.referenceLog j z.re + t.2.2.2 * (Tf.test i).path.enteringExceptional j) ∧
            (z ∈ ((Tf.test i).geometry.room sign j).fringe →
              logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
                t.1 + t.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
                  t.2.2.1 * (Tf.test i).path.referenceLog j z.re)) := by
    intro sign j α
    by_cases hp : X.LabelWeighted array sign j α
    · obtain ⟨Aw, Bw, Cw, Dw, hA, hB, hC, hD, h⟩ :=
        weightedFamily_weightedEstimate X array L sign j α hp
      exact ⟨(Aw, Bw, Cw, Dw), hA, hB, hC, hD, fun _ => h⟩
    · exact ⟨(0, 0, 0, 0), le_rfl, le_rfl, le_rfl, le_rfl, fun h => absurd h hp⟩
  choose F hFnn1 hFnn2 hFnn3 hFnn4 hFspec using hF
  let G : Bool × PacketLabel m → ℝ × ℝ × ℝ × ℝ := fun p =>
    if h : p.2.1.val < m then F p.1 ⟨p.2.1.val, h⟩ p.2.2 else (0, 0, 0, 0)
  have hGnn : ∀ p, 0 ≤ (G p).1 ∧ 0 ≤ (G p).2.1 ∧ 0 ≤ (G p).2.2.1 ∧ 0 ≤ (G p).2.2.2 := by
    intro p
    by_cases h : p.2.1.val < m
    · have hG : G p = F p.1 ⟨p.2.1.val, h⟩ p.2.2 := dif_pos h
      rw [hG]
      exact ⟨hFnn1 _ _ _, hFnn2 _ _ _, hFnn3 _ _ _, hFnn4 _ _ _⟩
    · have hG : G p = (0, 0, 0, 0) := dif_neg h
      rw [hG]
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).1, ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.1,
    ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.2.1, ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.2.2,
    Finset.sum_nonneg fun p _ => (hGnn p).1,
    Finset.sum_nonneg fun p _ => (hGnn p).2.1,
    Finset.sum_nonneg fun p _ => (hGnn p).2.2.1,
    Finset.sum_nonneg fun p _ => (hGnn p).2.2.2, ?_⟩
  intro R ι Tf Ev hjet hside hrooms hEv hL
  let H : Bool → (j : Fin m) → Space j.val → RateThreshold m := fun sign j α =>
    if hp : X.LabelWeighted array sign j α then
      Classical.choose (hFspec sign j α hp R ι Tf Ev hjet hside hrooms hEv hL)
    else ⟨[]⟩
  have hHcomp : ∀ sign j α, ∀ e ∈ (H sign j α).comparisons,
      ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    intro sign j α e he
    by_cases hp : X.LabelWeighted array sign j α
    · simp only [H, dif_pos hp] at he
      exact (Classical.choose_spec (hFspec sign j α hp R ι Tf Ev hjet hside hrooms hEv hL)).1 e he
    · simp only [H, dif_neg hp, List.not_mem_nil] at he
  let Hlabels : Bool × PacketLabel m → List (RateExpression m × ℝ) := fun p =>
    if h : p.2.1.val < m then (H p.1 ⟨p.2.1.val, h⟩ p.2.2).comparisons else []
  let Hsum : RateThreshold m := ⟨(Hilbert16.OwningSymbols.tailGrowthLabels L).toList.flatMap Hlabels⟩
  refine ⟨Hsum, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
    by_cases h : p.2.1.val < m
    · simp only [Hlabels, dif_pos h] at he
      exact hHcomp p.1 ⟨p.2.1.val, h⟩ p.2.2 e he
    · simp only [Hlabels, dif_neg h, List.not_mem_nil] at he
  intro i sign j α hlabel hp v hv z hz sampleMem hready herr hgap hu0
  have hreadylocal : (H sign j α).Ready (Tf.test i).path z.re := by
    intro e he
    apply hready e
    apply List.mem_flatMap.mpr
    refine ⟨(sign, ⟨j.castSucc, α⟩), Finset.mem_toList.mpr hlabel, ?_⟩
    change e ∈ (if h : j.val < m then (H sign ⟨j.val, h⟩ α).comparisons else [])
    rw [dif_pos j.isLt]
    exact he
  have hreadyChosen :
      (Classical.choose (hFspec sign j α hp R ι Tf Ev hjet hside hrooms hEv hL)).Ready
        (Tf.test i).path z.re := by
    simpa only [H, dif_pos hp] using hreadylocal
  have hb := (Classical.choose_spec
    (hFspec sign j α hp R ι Tf Ev hjet hside hrooms hEv hL)).2
      i hlabel v hv z hz sampleMem hreadyChosen herr hgap hu0
  have hGeq : G (sign, ⟨j.castSucc, α⟩) = F sign j α := dif_pos j.isLt
  have hσ0 : 0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans (abs_nonneg _) h.2
  have h1 : (F sign j α).1 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).1 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).1) (fun p _ => (hGnn p).1) hlabel
  have h2 : (F sign j α).2.1 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.1 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).2.1) (fun p _ => (hGnn p).2.1) hlabel
  have h3 : (F sign j α).2.2.1 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.2.1 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).2.2.1) (fun p _ => (hGnn p).2.2.1) hlabel
  have h4 : (F sign j α).2.2.2 ≤ ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (G p).2.2.2 := by
    rw [← hGeq]
    exact Finset.single_le_sum (f := fun p => (G p).2.2.2) (fun p _ => (hGnn p).2.2.2) hlabel
  have e2 := mul_le_mul_of_nonneg_right h2 hσ0
  have e3 := mul_le_mul_of_nonneg_right h3 hu0
  have e4 := mul_le_mul_of_nonneg_right h4
    (weightedFamily_enteringExceptional_nonneg (Tf.test i).path j)
  constructor
  · exact hb.1.trans (by linarith)
  · intro hzfringe
    exact (hb.2 hzfringe).trans (by linarith)

/-- Present labels after the leading node (weighted bins and final bands): on every controlled family, for a
threshold whose comparisons are comparisons of the family, the raw jets are bounded by an affine function of the
band scale, reference logarithm and entering exceptional constant. On the fringe the exceptional term is absent.
All constants depend only on the smaller request. Source:
`08-mixed.tex:553–675,1138–1183`; `04-calculus.tex:46–60`. -/
private theorem weightedFamily_binEstimate (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b) :
    ∃ Ab Bb Cb Db : ℝ, 0 ≤ Ab ∧ 0 ≤ Bb ∧ 0 ≤ Cb ∧ 0 ≤ Db ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
        (∀ i, ChartTestRooms X.extension (Tf.test i)) →
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ i sign (j : Fin m) (α : Space j.val),
            (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
            (X.LabelWeighted array sign j α ∨ X.LabelFinal array sign j α) →
            ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            H.Ready (Tf.test i).path z.re →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤ (Tf.test i).path.referenceLog j z.re) →
            0 ≤ (Tf.test i).path.referenceLog j z.re →
            (logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              Ab + Bb * (((Tf.test i).geometry.determination sign j).scale j z).re +
                Cb * (Tf.test i).path.referenceLog j z.re + Db * (Tf.test i).path.enteringExceptional j) ∧
            (z ∈ ((Tf.test i).geometry.room sign j).fringe →
              logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
                Ab + Bb * (((Tf.test i).geometry.determination sign j).scale j z).re +
                  Cb * (Tf.test i).path.referenceLog j z.re) := by
  obtain ⟨Af, Bf, Cf, hAf, hBf, hCf, hfin⟩ := weightedFamily_finalSum X array L
  obtain ⟨Aw, Bw, Cw, Dw, hAw, hBw, hCw, hDw, hwgt⟩ := weightedFamily_weightedSum X array L
  refine ⟨Af + Aw, Bf + Bw, Cf + Cw, Dw, add_nonneg hAf hAw, add_nonneg hBf hBw,
    add_nonneg hCf hCw, hDw, ?_⟩
  intro R ι Tf Ev hjet hside hrooms hEv hL
  obtain ⟨H, hH, hbw⟩ := hwgt R ι Tf Ev hjet hside hrooms hEv hL
  refine ⟨H, hH, ?_⟩
  intro i sign j α hlabel hcase w' hw z hz sampleMem hready herr hgap hu0
  have hσ0 : 0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans (abs_nonneg _) h.2
  rcases hcase with hwt | hfn
  · have h := hbw i sign j α hlabel hwt w' hw z hz sampleMem hready herr hgap hu0
    constructor
    · nlinarith [h.1, mul_nonneg hBf hσ0, mul_nonneg hCf hu0]
    · intro hzfringe
      nlinarith [h.2 hzfringe, mul_nonneg hBf hσ0, mul_nonneg hCf hu0]
  · have h := hfin R ι Tf Ev hjet hside hrooms hEv hL i sign j α hlabel hfn w' hw z hz sampleMem
      herr hgap hu0
    constructor
    · nlinarith [mul_nonneg hBw hσ0, mul_nonneg hCw hu0,
        mul_nonneg hDw (weightedFamily_enteringExceptional_nonneg (Tf.test i).path j)]
    · intro hzfringe
      nlinarith [mul_nonneg hBw hσ0, mul_nonneg hCw hu0]

/-- Absent labels have zero raw jets on the room domain. Source: `08-mixed.tex:1138–1155`. -/
private theorem weightedFamily_absentRawJet_zero (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (habs : X.LabelAbsent array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign ⟨j.castSucc, α⟩).jet w z = 0 := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign ⟨j.castSucc, α⟩ := by
    exact hlabel
  have hroot : label.1 ≠ 0 := by
    intro h
    exact habs.1 (congrArg Fin.val h)
  let g := ((X.jet array).toCore X.nodes_pos).raw sign label
  have hrawCore : ((X.jet array).toCore X.nodes_pos).raw sign label =
      zeroLifted (FlagLift F) (n + k) := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign label = _
    unfold mixedRaw
    have habsent : labelAbsent
        (supportPacketTree array X.monoid X.monoid_finite) sign label := by
      change labelAbsent (X.jet array).tree sign label
      exact habs.2
    rw [if_neg hroot, if_pos habsent]
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    simpa [g] using hrawCore
  obtain ⟨W, r, _, hW, _, hlocal⟩ :=
    (E.raw sign label).locally_represented z hdom
  have hjet := (hlocal z ⟨hW, hdom⟩).2 w
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (cast (congrArg LiftedFunction.Representative hraw) r) :=
        weightedFamily_liftedValue_eq_of_eq hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (E.raw sign label).jet w z = complexIndependentJet w (g.value r) (T.input z) := by
      simpa [g] using hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (weightedFamily_complexIndependentJet_const_zero w) (T.input z)

/-- Label growth of the jet of a charge chart on every controlled family with the chart rooms and chart background
evaluations, of a request of jet order at least two and side weight at least `2 + X.extraWeight`, at a constant
depending only on the smaller request. Source: `08-mixed.tex:1226–1423`; `07-regular.tex:528–533,568–600`.
The finite growth constant counts both labels and designated uses, whose
representatives are given on the family's common interval.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,288–304`. -/
theorem MixedWeightedChart.familyLabelGrowth (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (L : PacketRequest m n k b) :
    ∃ g : ℝ, 0 ≤ g ∧ ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
      (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
      2 ≤ R.jetOrder → 2 + X.extraWeight ≤ R.minimumSideWeight →
      (∀ i, ChartTestRooms X.extension (Tf.test i)) →
      (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
      L.GrowthDemandRefines R → PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L g := by
  classical
  obtain ⟨Acent, Ccent, hCcent, hcentralGrowth⟩ := weightedFamily_centralEstimate X array L
  obtain ⟨Ab, Bb, Cb, Db, hAb, hBb, hCb, hDb, hbinGrowth⟩ := weightedFamily_binEstimate X array L
  have hballBase : Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) ⊆ X.baseExtension.domain := by
    intro z hz
    have hz4 : z ∈ Metric.ball (fun j => (b j : ℂ)) (4 * X.radius) :=
      Metric.ball_subset_ball (by linarith [X.radius_pos]) hz
    have hdata := X.ball_inside hz4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hdata
    exact hdata.1.1.1
  obtain ⟨Mbg, hMbg⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
    hballBase L.derivatives
  let Mbg₁ : ℝ := max 1 Mbg
  have hMbg₁ : 1 ≤ Mbg₁ := le_max_left _ _
  let Abg : ℝ := Real.log Mbg₁
  have hAbg : 0 ≤ Abg := by
    dsimp [Abg]
    exact Real.log_nonneg hMbg₁
  let Aall : ℝ := |Acent| + Ab + Abg
  let Call : ℝ := Ccent + Cb
  let Ball : ℝ := Bb
  have hCall : 0 ≤ Call := by dsimp [Call]; linarith
  have hBall : 0 ≤ Ball := hBb
  let Kabs : ℝ := |Aall| + |Call|
  let g : ℝ := Ball + Kabs + Db
  have hKabs : 0 ≤ Kabs := by dsimp [Kabs]; positivity
  have hg : 0 ≤ g := add_nonneg (add_nonneg hBall hKabs) hDb
  have hDg : Db ≤ g := by dsimp [g]; linarith
  refine ⟨g, hg, ?_⟩
  intro R ι Tf Ev hjet hside hrooms hEv hL covered
  obtain ⟨T₀, hT₀, hAbsorb⟩ :=
    weightedFamily_exists_log_absorb Aall Call Tf.commonBound Tf.commonBound_positive
  let last : Fin m := ⟨m - 1, by have hm := X.nodes_pos; omega⟩
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (Tf.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨Hb, hHbExpr, hbinBound⟩ := hbinGrowth R ι Tf Ev hjet hside hrooms hEv hL
  let H0 : RateThreshold m := ⟨
    ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
      [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0⟩
  let H : RateThreshold m := ⟨H0.comparisons ++ Hb.comparisons⟩
  have hHexpressions : ∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have he' : e ∈ H0.comparisons ++ Hb.comparisons := he
    rcases List.mem_append.mp he' with hleft | hbin
    · change e ∈ ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
        [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0 at hleft
      rcases List.mem_append.mp hleft with hlogs | hlast
      · rcases List.mem_append.mp hlogs with hlogs' | hlast'
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlogs'
          obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons j
          exact ⟨t, ht, hte.symm⟩
        · simp only [List.mem_singleton] at hlast'
          subst e
          obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons last
          exact ⟨t, ht, hte.symm⟩
      · obtain ⟨j, l, hjl, heq⟩ := mem_allGapComparisons.mp hlast
        subst e
        obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons j l hjl
        exact ⟨t, ht, hte.symm⟩
    · exact hHbExpr e hbin
  have hlogMem (j : Fin m) : (.logarithm j, T₀) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hlastMem : (.logarithm last, Real.exp U) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hgapMem {j l : Fin m} (hjl : j < l) :
      (gapExpression j l, 0) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_right
    exact mem_allGapComparisons.mpr ⟨j, l, hjl, rfl⟩
  have hreadyFacts (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      T₀ ≤ (Tf.test i).path.referenceLog j z.re ∧
      (Tf.test i).geometry.error.value z.re ≤ 1 ∧
      ∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
        (Tf.test i).path.referenceLog j z.re := by
    let T' := Tf.test i
    have hLj : T₀ ≤ T'.path.referenceLog j z.re :=
      hready (.logarithm j, T₀) (hlogMem j)
    have hroom : z ∈ (T'.geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hroomData : (T'.geometry.room sign j).start < z.re ∧
        (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
      simpa [BandRoom.domain] using hroom
    have hlastEq : T'.path.smallestNode = last := by
      apply Fin.ext
      have hs := T'.path.smallest_last
      simp [last]
      omega
    have hlast : Real.exp U ≤ T'.path.referenceLog last z.re :=
      hready (.logarithm last, Real.exp U) hlastMem
    have hpathStart : T'.path.start < z.re := by
      have hstart := hroomData.1
      rw [T'.geometry.common_start] at hstart
      exact lt_of_le_of_lt T'.geometry.path_start hstart
    have hzU : U ≤ z.re := by
      rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hlast
      exact hlast
    have herr : T'.geometry.error.value z.re ≤ 1 := by
      exact (Tf.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hroom)).trans (hU z.re hzU).le
    have hgap : ∀ l, j ≤ l → T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by
      intro l hjl
      by_cases heq : j = l
      · subst l
        rfl
      · have hjl' : j < l := lt_of_le_of_ne hjl heq
        have h := hready (gapExpression j l, 0) (hgapMem hjl')
        change 0 ≤ (gapExpression j l).eval T'.path z.re at h
        simp [gapExpression, RateExpression.eval] at h
        linarith
    exact ⟨hLj, herr, hgap⟩
  have hScaleAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨_, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have h := weightedFamily_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans (abs_nonneg _) h.2
  have hAbsorbAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re ≤
        Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨hLj, _, _⟩ := hreadyFacts i sign j z hz hready
    have hbuffer := weightedFamily_inwardFloor Tf i sign j z hz
    have hAbs := hAbsorb ((Tf.test i).path.referenceLog j z.re)
      (Real.exp ((Tf.test i).path.referenceLog j z.re) /
        (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
          ((Tf.test i).geometry.sidePower + 1)))
      (Tf.test i).geometry.sidePower hLj (Tf.test i).geometry.sidePower_upper le_rfl
    calc
      _ ≤ (|Aall| + |Call|) *
          (Real.exp ((Tf.test i).path.referenceLog j z.re) /
            (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
              ((Tf.test i).geometry.sidePower + 1))) := hAbs
      _ = Kabs * (Real.exp ((Tf.test i).path.referenceLog j z.re) /
          (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
            ((Tf.test i).geometry.sidePower + 1))) := rfl
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hbuffer hKabs
  have hTotalAffine (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have hAbs := hAbsorbAt i sign j z hz hready
    calc
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
          add_le_add hAbs le_rfl
      _ = (Ball + Kabs) * (((Tf.test i).geometry.determination sign j).scale j z).re := by ring
      _ ≤ g * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right (by dsimp [g]; linarith) (hScaleAt i sign j z hz hready)
  have hrawBelow : ∀ i sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
      ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (Tf.test i).path z.re →
      (logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re +
          g * (Tf.test i).path.enteringExceptional j) ∧
      (z ∈ ((Tf.test i).geometry.room sign j).fringe →
        logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          g * (((Tf.test i).geometry.determination sign j).scale j z).re) := by
    intro i sign j α hlabel w' hw z hz sampleMem hready
    obtain ⟨hLj, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have henter := weightedFamily_enteringExceptional_nonneg (Tf.test i).path j
    have heterm := mul_le_mul_of_nonneg_right hDg henter
    rcases X.label_cover array sign j α with hcentral | hbin | hfinal | habsent
    · have hcentralLog := hcentralGrowth R ι Tf Ev hjet hside hrooms hEv hL i sign j α
        hlabel hcentral w' hw z hz sampleMem herr hgap
      have hcentralAffine : Acent + Ccent * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re := by
        have hCle : Ccent ≤ Call := by dsimp [Call]; linarith [hCb]
        have hCterm := mul_le_mul_of_nonneg_right hCle huNonneg
        dsimp [Aall]
        linarith [le_abs_self Acent, hCterm, hAb, hAbg]
      have hstrong : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re :=
        hcentralLog.trans hcentralAffine
      have hweak : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        hstrong.trans (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
      have hb := hweak.trans (hTotalAffine i sign j z hz hready)
      exact ⟨hb.trans (le_add_of_nonneg_right (mul_nonneg hg henter)), fun _ => hb⟩
    · have hbinLog := hbinBound i sign j α hlabel (Or.inl hbin) w' hw z hz sampleMem
        (fun e he => hready e (List.mem_append_right _ he)) herr hgap (by linarith)
      have hbinAffine : Ab + Bb * (((Tf.test i).geometry.determination sign j).scale j z).re +
          Cb * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
        have hCle : Cb ≤ Call := by dsimp [Call]; linarith [hCcent]
        have hCterm := mul_le_mul_of_nonneg_right hCle huNonneg
        dsimp [Aall, Ball]
        linarith [le_abs_self Acent, hCterm, hAbg, abs_nonneg Acent]
      have haff := hbinAffine.trans (hTotalAffine i sign j z hz hready)
      constructor
      · linarith [hbinLog.1]
      · intro hzfringe
        exact (hbinLog.2 hzfringe).trans haff
    · have hbinLog := hbinBound i sign j α hlabel (Or.inr hfinal) w' hw z hz sampleMem
        (fun e he => hready e (List.mem_append_right _ he)) herr hgap (by linarith)
      have hbinAffine : Ab + Bb * (((Tf.test i).geometry.determination sign j).scale j z).re +
          Cb * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
        have hCle : Cb ≤ Call := by dsimp [Call]; linarith [hCcent]
        have hCterm := mul_le_mul_of_nonneg_right hCle huNonneg
        dsimp [Aall, Ball]
        linarith [le_abs_self Acent, hCterm, hAbg, abs_nonneg Acent]
      have haff := hbinAffine.trans (hTotalAffine i sign j z hz hready)
      constructor
      · linarith [hbinLog.1]
      · intro hzfringe
        exact (hbinLog.2 hzfringe).trans haff
    · have hzero := weightedFamily_absentRawJet_zero X array (Ev i) sampleMem habsent
        hbelowDom w'
      simp only [hzero, logPlusNorm, norm_zero, max_eq_left (zero_le_one), Real.log_one]
      exact ⟨add_nonneg (mul_nonneg hg hscaleNonneg) (mul_nonneg hg henter),
        fun _ => mul_nonneg hg hscaleNonneg⟩
  have hbackgroundBelow : ∀ i sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l →
      ∀ w' ∈ L.derivatives, ∀ z,
        z ∈ ((Tf.test i).geometry.room sign j).belowSide →
        H.Ready (Tf.test i).path z.re →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
          g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α l hreq w' hw z hz hready
    obtain ⟨hLj, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hpre : z ∈ chartPreimage (Tf.test i) X.extension.domain := (hEv i).1 sign j hbelowDom
    have hbgNorm := weightedFamily_backgroundJetBound X array (Ev i) (hEv i) l sign
      ⟨j.castSucc, α⟩ w' z hpre Mbg (fun x hx => hMbg l w' hw x hx)
    have hbgLog : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤ Abg := by
      have hmax : max 1 ‖((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z‖ ≤ Mbg₁ :=
        max_le hMbg₁ hbgNorm
      unfold logPlusNorm Abg
      exact Real.log_le_log (by positivity) hmax
    have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith [hLj, hT₀]
    have hbgAffine : Abg ≤ Aall + Call * (Tf.test i).path.referenceLog j z.re := by
      dsimp [Aall, Call]
      have hCterm : 0 ≤ (Ccent + Cb) * (Tf.test i).path.referenceLog j z.re :=
        mul_nonneg hCall huNonneg
      linarith [hAb, abs_nonneg Acent]
    have hbgWeak : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
        Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
      (hbgLog.trans hbgAffine).trans
        (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
    exact hbgWeak.trans (hTotalAffine i sign j z hz hready)
  obtain ⟨U, hU, ready, sampleDomain⟩ := covered.growthWindow H hHexpressions
  refine ⟨U, hU, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α w' hw z hz
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels hz.2.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z hz
    have hbelow := hrawBelow i sign j α hlabel w' hw z hz.1.1 sampleMem (ready i _ hz.1.2)
    exact hbelow.1
  · intro i sign j α w' hw z hz demand
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels demand.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z
      ⟨⟨BandRoom.fringe_subset_belowSide _ hz.1, hz.2⟩, demand⟩
    have hbelow := hrawBelow i sign j α hlabel w' hw z
      (BandRoom.fringe_subset_belowSide _ hz.1) sampleMem (ready i _ hz.2)
    exact hbelow.2 hz.1
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    have hbelow := hbackgroundBelow i sign j α l hreq w' hw z hz hready
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (weightedFamily_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    exact hbackgroundBelow i sign j α l hreq w' hw z
      (BandRoom.fringe_subset_belowSide _ hz) hready

end Hilbert16.MixedLayers
