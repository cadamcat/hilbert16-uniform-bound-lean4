import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsEmpty
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Coverage
import Hilbert16.MixedLayers.Charge.Growth
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.AbsentDomainJet
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.BackgroundGrowth
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.CanonicalNormalization
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.CauchyLogBound
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.CentralDomainJet
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.HolomorphicSources
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.NormalizationGrowth
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.NormalizationJet
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.PrefixDomainJet
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RawAnalytic
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RemoveSources
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.Retaylor
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.TerminalOverlay
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.UnweakenTransition
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Pending.PlanKeeps
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Charge.Pending.Sources
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.Transitions
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartDefectDomain
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.RawPlanning
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-! # Column certificates of a charge chart on the frame overlays -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem charge_coefficientBox_of_near {S : MixedSpec} {am ir pr d : ℝ}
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

set_option maxHeartbeats 1600000 in
/-- The central passage is uniformly holomorphic and bounded on inverse-polynomial scale balls.
Source: `08-mixed.tex:209–305`; `04-calculus.tex:90–158`. -/
private theorem charge_central_ball (X : MixedChargeChart G c₀ word A) :
    ∃ C₀ ε M : ℝ, 1 ≤ C₀ ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ M ∧
      ∀ (j : Fin m) (W : ℝ), 1 ≤ W → ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ X.boxRoom →
        (X.baseData.point x₀).1 ∈ mixedComparableDomain c₀ X.passage.threshold
          X.passage.slope X.passage.ratioRadius →
        j ≤ mixedLeadNode A →
        (∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W) →
        AnalyticOnNhd ℂ
          (fun x => mixedComplexJet X.passage C word (X.baseData.point x))
          (Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)),
          ‖mixedComplexJet X.passage C word (X.baseData.point x)‖ ≤ M := by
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
  refine ⟨C₀, ε₁, M₁, hC₀, hε₁, hε₁le, hM₁pos.le, ?_⟩
  intro j W hW x₀ hxbox hq₀ hjlead hηscales
  have hOrdBall := (X.boxRoom_sub hxbox).1.2
  have hcoeff₀ : (X.data.point x₀).2 ∈
      mixedCoefficientBox S B.amplitude B.inputRadius B.parameterRadius :=
    (X.boxRoom_sub hxbox).2
  let r : ℝ := ε₁ / (C₀ * W) ^ (m + 1)
  let f : ComplexSpace (n + k) → ℂ :=
    fun x => mixedComplexJet X.passage C word (X.baseData.point x)
  have hpointEq : X.data.point = X.baseData.point := by
    funext x
    rfl
  have hcentralBound :
      AnalyticOnNhd ℂ f (Metric.ball x₀ r) ∧
        ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ := by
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
        have hbump := charge_coefficientBox_of_near hcoeff0' (hcoeffMove.trans hε₁δb)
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
        exact hq₀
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
        have hbump := charge_coefficientBox_of_near hcoeff0' (hcoeffMove.trans hε₁δb)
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
        hq₀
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
  exact hcentralBound

/-- The central jets have logarithmic growth linear in the logarithmic scale bound.
Source: `08-mixed.tex:209–305`; `04-calculus.tex:90–158,245–313`. -/
private theorem charge_central_logBound (X : MixedChargeChart G c₀ word A) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : Fin m) (s : ℝ), 0 ≤ s →
      ∀ x₀ : ComplexSpace (n + k), complexOrdinaryPart x₀ ∈ X.boxRoom →
        (X.baseData.point x₀).1 ∈ mixedComparableDomain c₀ X.passage.threshold
          X.passage.slope X.passage.ratioRadius → j ≤ mixedLeadNode A →
        (∀ l, j ≤ l → logPlusNorm (flagScales X.extension x₀ l) ≤ s) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (fun x => mixedComplexJet X.passage C word (X.baseData.point x)) x₀) ≤ K * s + K := by
  obtain ⟨C₀, ε, M, hC₀, hε, hε₁, hM, hball⟩ := charge_central_ball X
  obtain ⟨Aa, Bb, hAa, hBb, hjet⟩ :=
    exists_exponentialRadius_logJetBound (d := n + k) (m + 1) N C₀ ε M 0
      hC₀ hε hε₁ hM le_rfl
  refine ⟨Aa + 2 * Bb + 1, by positivity, ?_⟩
  intro j s hs x₀ hx hq hj hscale w hw
  have hW : 1 ≤ Real.exp s := by simpa using Real.exp_le_exp.mpr hs
  have hnorm : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ Real.exp s := by
    intro l hl
    calc
      _ ≤ max 1 ‖flagScales X.extension x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales X.extension x₀ l)) := by
        rw [logPlusNorm, Real.exp_log (by positivity)]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr (hscale l hl)
  obtain ⟨ha, hb⟩ := hball j (Real.exp s) hW x₀ hx hq hj hnorm
  have ha' : AnalyticOnNhd ℂ
      (fun x => mixedComplexJet X.passage C word (X.baseData.point x))
      (Metric.ball x₀ (ε * Real.exp (-(0 * s)) / (C₀ * Real.exp s) ^ (m + 1))) := by
    simpa using ha
  have hb' : ∀ x ∈ Metric.ball x₀
      (ε * Real.exp (-(0 * s)) / (C₀ * Real.exp s) ^ (m + 1)),
      ‖mixedComplexJet X.passage C word (X.baseData.point x)‖ ≤ M * Real.exp (0 * s) := by
    simpa using hb
  have h := hjet (Real.exp s) s hW hs _ x₀ w hw ha' hb'
  rw [Real.log_exp] at h
  nlinarith

/-- Charge extractions have logarithmic jet growth linear in the retained scale sizes.
Source: `08-mixed.tex:438–517,1138–1225`; `04-calculus.tex:90–158,245–313`. -/
private theorem charge_prefix_logBound (X : MixedChargeChart G c₀ word A)
    (N : ℕ) (j : Fin m) (α : Space j.val)
    (hlead : (mixedLeadNode A).val < j.val) (hν : 0 ≤ mixedLeadCharge A α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ), 0 ≤ s →
      ∀ x₀ ∈ (X.rawPres _ hν).extractDomain j.val,
        (∀ l, j ≤ l → |(flagScales X.extension x₀ l).re| +
          logPlusNorm (flagScales X.extension x₀ l) ≤ s) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀) ≤ K * s + K := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ := X.prefix_ball j α hlead hν
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hε₁ : ε ≤ 1 := min_le_right _ _
  obtain ⟨Aa, Bb, hAa, hBb, hjet⟩ :=
    exists_exponentialRadius_logJetBound (d := n + k) (m + 1) N C₀ ε M c
      hC₀ hε hε₁ hM hc
  refine ⟨Aa + 2 * Bb + 1, by positivity, ?_⟩
  intro s hs x₀ hx hscale w hw
  have hW : 1 ≤ Real.exp s := by simpa using Real.exp_le_exp.mpr hs
  have hnorm : ∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ Real.exp s := by
    intro l hl
    have hh := hscale l hl
    have hlog : logPlusNorm (flagScales X.extension x₀ l) ≤ s := by
      linarith [abs_nonneg (flagScales X.extension x₀ l).re]
    change ‖flagScales X.extension x₀ l‖ ≤ Real.exp s
    calc
      _ ≤ max 1 ‖flagScales X.extension x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales X.extension x₀ l)) := by
        rw [logPlusNorm, Real.exp_log (by positivity)]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hlog
  have hreal : ∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s := by
    intro l hl
    have hlog : 0 ≤ logPlusNorm (flagScales X.extension x₀ l) :=
      Real.log_nonneg (le_max_left _ _)
    have hh := hscale l hl
    change |(flagScales X.extension x₀ l).re| ≤ s
    linarith
  obtain ⟨ha, hb⟩ := hball (Real.exp s) s hW hs x₀ hx hnorm hreal
  have hrad : ε * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) ≤
      ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) := by
    gcongr
    exact min_le_left _ _
  have ha' : AnalyticOnNhd ℂ ((X.rawPres _ hν).extract j.val j.isLt.le α)
      (Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1))) :=
    ha.mono (Metric.ball_subset_ball hrad)
  have hb' : ∀ x ∈ Metric.ball x₀
      (ε * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1)),
      ‖(X.rawPres _ hν).extract j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s) :=
    fun x hx => hb x (Metric.ball_subset_ball hrad hx)
  have h := hjet (Real.exp s) s hW hs _ x₀ w hw ha' hb'
  rw [Real.log_exp] at h
  nlinarith

/-- A nonterminal raw label is controlled by the scales retained by any room in its domain.
Source: `08-mixed.tex:209–517,1138–1225`; `04-calculus.tex:90–158,245–313`. -/
private theorem charge_nonterminal_logBound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (N : ℕ) (sign : Bool) (j : Fin m) (α : Space j.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R}
      (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
      (sign' : Bool) (rj : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → rj ≤ j →
      z ∈ (T.geometry.room sign' rj).domain → T.ordinary.value z ∈ X.boxRoom →
      z ∈ Ev.domain sign ⟨j.castSucc, α⟩ →
      (∀ l, rj ≤ l → |((T.geometry.determination sign' rj).scale l z).re| +
        logPlusNorm ((T.geometry.determination sign' rj).scale l z) ≤ s) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm ((Ev.raw sign ⟨j.castSucc, α⟩).jet w z) ≤ K * s + K := by
  rcases X.label_cover array sign j α with hc | hp | ha
  · obtain ⟨K₀, hK₀, hb⟩ := charge_central_logBound X N
    refine ⟨K₀, hK₀, ?_⟩
    intro R T Ev sign' rj z s hs hrj hz hbox hd hscale w hw
    obtain ⟨hx, hjet⟩ := X.central_raw_jet_eq_of_mem_domain array Ev hc hd
    have hord : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input]
    have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos Ev sign' rj z hz
    have hinput := flagScales_input_eq_scale X.extension T hz hbg
    have hjlead : j ≤ mixedLeadNode A := by
      rcases hc with hj | ⟨_, hj⟩
      · exact Fin.le_def.mpr (by simp [hj])
      · exact hj
    rw [hjet w]
    apply hb j s hs (T.input z) (by simpa [hord] using hbox) hx.2.1 hjlead
      (fun l hjl => ?_) w hw
    rw [hinput l]
    have hh := hscale l (hrj.trans hjl)
    linarith [abs_nonneg ((T.geometry.determination sign' rj).scale l z).re]
  · by_cases hν : 0 ≤ mixedLeadCharge A α
    · obtain ⟨K₀, hK₀, hb⟩ := charge_prefix_logBound X N j α hp.2.2 hν
      refine ⟨K₀, hK₀, ?_⟩
      intro R T Ev sign' rj z s hs hrj hz _ hd hscale w hw
      obtain ⟨hx, hjet⟩ :=
        (X.prefix_raw_jet_eq_of_mem_domain array Ev hp hd).1 hν
      have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos Ev sign' rj z hz
      have hinput := flagScales_input_eq_scale X.extension T hz hbg
      rw [hjet w]
      apply hb s hs (T.input z) hx (fun l hjl => ?_) w hw
      rw [hinput l]
      exact hscale l (hrj.trans hjl)
    · refine ⟨0, le_rfl, ?_⟩
      intro R T Ev sign' rj z s hs hrj hz hbox hd hscale w hw
      rw [(X.prefix_raw_jet_eq_of_mem_domain array Ev hp hd).2 hν w]
      simp [logPlusNorm]
  · refine ⟨0, le_rfl, ?_⟩
    intro R T Ev sign' rj z s hs hrj hz hbox hd hscale w hw
    rw [X.absent_raw_jet_eq_zero_of_mem_domain array Ev ha hd w]
    simp [logPlusNorm]

/-- Later-band factors inherit a common vanishing scale bound.
Source: `03-separation.tex:187–204`; `04-calculus.tex:245–313,407–429`. -/
private theorem charge_join_scaleDomination (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hbox : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (T.test i).ordinary.value z ∈ X.boxRoom)
    (Kbg : ℝ) (hKbg : 0 ≤ Kbg)
    (hbg : ∀ i sign j l w, w ∈ R.derivatives → ∀ z,
      z ∈ ((T.test i).geometry.room sign j).domain →
        logPlusNorm (((Ev i).background sign j l).jet w z) ≤ Kbg)
    (hbgraw : ∀ i sign j α l, RequestedBackgroundLabel R sign j α l →
      ∀ w ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ Kbg)
    : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ i (j₀ : Fin m) (z : ℂ) (s : ℝ),
      (∀ sign (l l' : Fin m), j₀ < l → l ≤ l' →
        z ∈ ((T.test i).geometry.room sign l).domain →
        |(((T.test i).geometry.determination sign l).scale l' z).re| +
          logPlusNorm (((T.test i).geometry.determination sign l).scale l' z) ≤ s) →
      JoinFactorsBoundedAt T Ev i j₀ z (K₀ * s + K₀) := by
  classical
  let N := R.derivatives.sup List.length
  let Cf : Bool × PacketLabel m → ℝ := fun p =>
    if h : p.2.1.val < m then
      (charge_nonterminal_logBound X array N p.1 ⟨p.2.1.val, h⟩ p.2.2).choose
    else 0
  let values := insert 1 (insert Kbg ((requestedMainLabels R).image Cf))
  let K₀ : ℝ := values.max' (Finset.insert_nonempty _ _)
  have hK₁ : 1 ≤ K₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hK₀ : 0 ≤ K₀ := zero_le_one.trans hK₁
  have hKb : Kbg ≤ K₀ :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hKr : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ requestedMainLabels R →
      (charge_nonterminal_logBound X array N sign j α).choose ≤ K₀ := by
    intro sign j α hl
    have hmem : Cf (sign, ⟨j.castSucc, α⟩) ∈ (requestedMainLabels R).image Cf :=
      Finset.mem_image.mpr ⟨(sign, ⟨j.castSucc, α⟩), hl, rfl⟩
    have hh : Cf (sign, ⟨j.castSucc, α⟩) ≤ K₀ :=
      Finset.le_max' values _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
    dsimp only [Cf] at hh
    split_ifs at hh with h
    · exact hh
    · exact (h j.isLt).elim
  refine ⟨K₀, hK₁, ?_⟩
  intro i j₀ z s hscale
  have hs_room : ∀ sign (l : Fin m), j₀ < l →
      z ∈ ((T.test i).geometry.room sign l).domain → 0 ≤ s := by
    intro sign l hj hz
    have hh := hscale sign l l hj le_rfl hz
    have h0 : 0 ≤ logPlusNorm (((T.test i).geometry.determination sign l).scale l z) :=
      Real.log_nonneg (le_max_left _ _)
    linarith [abs_nonneg (((T.test i).geometry.determination sign l).scale l z).re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign l α hj hl w hw hz hd
    have hs := hs_room sign l hj hz
    have hraw := (charge_nonterminal_logBound X array N sign l α).choose_spec.2
      (Ev i) sign l z s hs le_rfl hz (hbox i sign l z hz) hd
      (fun q hlq => hscale sign l q hj hlq hz) w (Finset.le_sup hw)
    have hC := hKr sign l α (mem_requestedMainLabels.mpr hl.requestedMainLabel)
    calc
      _ ≤ (charge_nonterminal_logBound X array N sign l α).choose * s +
          (charge_nonterminal_logBound X array N sign l α).choose := hraw
      _ ≤ K₀ * s + K₀ := add_le_add (mul_le_mul_of_nonneg_right hC hs) hC
  · intro sign l α l' hj hl w hw hz _ hd
    have hs := hs_room sign l hj hz
    calc
      _ ≤ Kbg := hbgraw i sign l α l' hl w hw z hz
      _ ≤ K₀ * s + K₀ := by nlinarith
  · intro sign l l' hj w hw hz
    have hs := hs_room sign l hj hz
    calc
      _ ≤ Kbg := hbg i sign l l' w hw z hz
      _ ≤ K₀ * s + K₀ := by nlinarith
  · intro sign l l' hj hll hz
    have hs := hs_room sign l hj hz
    calc
      _ ≤ s := hscale sign l l' hj hll hz
      _ ≤ K₀ * s + K₀ := by nlinarith

/-- On retained raw domains, a bound for the scales controls every nonterminal factor.
Terminal factors require a uniform ordinary-jet estimate on the working room.
Source: `08-mixed.tex:438–517,1138–1225`; `04-calculus.tex:90–158,245–313`. -/
private theorem charge_cutoff_factors (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (B : DifferentiatedPacketBounds T Ev)
    (hnorm : B.normalization = (fun i sign r _ => chartNormalization (Ev i) sign r))
    (hbox : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (T.test i).ordinary.value z ∈ X.boxRoom)
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (Kbg Kt : ℝ)
    (hbg : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (∀ l w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).background sign j l).jet w z) ≤ Kbg) ∧
      ∀ l sign' (j' : Fin m) (α : Space j'.val) w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet w z) ≤ Kbg)
    (hterminal : ∀ i sign α, α.1 = Fin.last m → R.RequestedMainLabel sign α →
      ∀ w ∈ R.derivatives, ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet w z) ≤ Kt) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ i sign (j : Fin m) (z : ℂ) (s : ℝ),
      z ∈ ((T.test i).geometry.room sign j).domain →
      (∀ sign' (j' l : Fin m), j' ≤ l →
        z ∈ ((T.test i).geometry.room sign' j').domain →
        |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤ s) →
      (∀ sign' α, (T.test i).MainLossDemandAt R sign' α z → ∀ w ∈ R.derivatives,
        z ∈ (Ev i).domain sign' α →
          logPlusNorm (((Ev i).raw sign' α).jet w z) ≤ K₀ * s + K₀) ∧
      (∀ sign' (j' : Fin m) (α : Space j'.val) l,
        RequestedBackgroundLabel R sign' j' α l → ∀ w ∈ R.derivatives,
        z ∈ (Ev i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ →
          logPlusNorm (((Ev i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet w z) ≤ K₀ * s + K₀) ∧
      (∀ l w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).background sign j l).jet w z) ≤ K₀ * s + K₀) ∧
      (∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ w ∈ R.derivatives,
        logPlusNorm ((B.normalization i sign r hr).jet w z) ≤ K₀ * s + K₀) := by
  classical
  let N := R.derivatives.sup List.length
  let Cf : Bool × PacketLabel m → ℝ := fun p =>
    if h : p.2.1.val < m then
      (charge_nonterminal_logBound X array N p.1 ⟨p.2.1.val, h⟩ p.2.2).choose
    else 0
  let Cn : NormalizationRequest m → ℝ := fun r => (X.normalization_logJetBound r N).choose
  let values := insert 1 (insert Kbg (insert Kt (((requestedMainLabels R).image Cf) ∪ (R.normalizations.image Cn))))
  let K₀ : ℝ := values.max' (Finset.insert_nonempty _ _)
  have hK₁ : 1 ≤ K₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hK₀ : 0 ≤ K₀ := zero_le_one.trans hK₁
  have hKb : Kbg ≤ K₀ :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hKt : Kt ≤ K₀ := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hKr : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ requestedMainLabels R →
      (charge_nonterminal_logBound X array N sign j α).choose ≤ K₀ := by
    intro sign j α hl
    have hmem : Cf (sign, ⟨j.castSucc, α⟩) ∈ (requestedMainLabels R).image Cf :=
      Finset.mem_image.mpr ⟨(sign, ⟨j.castSucc, α⟩), hl, rfl⟩
    have hh : Cf (sign, ⟨j.castSucc, α⟩) ≤ K₀ := Finset.le_max' values _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hmem))))
    dsimp only [Cf] at hh
    split_ifs at hh with h
    · exact hh
    · exact (h j.isLt).elim
  have hKn : ∀ r ∈ R.normalizations, Cn r ≤ K₀ := by
    intro r hr
    exact Finset.le_max' values _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)))))
  refine ⟨K₀, hK₁, ?_⟩
  intro i sign j z s hz hscale
  have hs : 0 ≤ s := by
    have hh := hscale sign j j le_rfl hz
    have hlog : 0 ≤ logPlusNorm (((T.test i).geometry.determination sign j).scale j z) :=
      Real.log_nonneg (le_max_left _ _)
    linarith [abs_nonneg (((T.test i).geometry.determination sign j).scale j z).re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign' α hl w hw hd
    rcases α with ⟨q, α⟩
    by_cases hq : q.val < m
    · let q' : Fin m := ⟨q.val, hq⟩
      change (T.test i).MainLossDemandAt R sign' ⟨q'.castSucc, α⟩ z at hl
      change z ∈ (Ev i).domain sign' ⟨q'.castSucc, α⟩ at hd
      change logPlusNorm (((Ev i).raw sign' ⟨q'.castSucc, α⟩).jet w z) ≤ _
      obtain ⟨roomSign, owner, howner, hroom⟩ := hdom i sign' ⟨q'.castSucc, α⟩ z hd
      have hraw := (charge_nonterminal_logBound X array N sign' q' α).choose_spec.2
        (Ev i) roomSign owner z s hs (Fin.le_def.mpr howner) hroom
        (hbox i roomSign owner z hroom) hd
        (fun l hol => hscale roomSign owner l hol hroom) w (Finset.le_sup hw)
      have hC := hKr sign' q' α (mem_requestedMainLabels.mpr hl.requestedMainLabel)
      exact hraw.trans (add_le_add (mul_le_mul_of_nonneg_right hC hs) hC)
    · have hlast : q = Fin.last m := by apply Fin.ext; simp only [Fin.val_last]; omega
      exact (hterminal i sign' ⟨q, α⟩ hlast hl.requestedMainLabel w hw z hd).trans (by nlinarith)
  · intro sign' j' α l _ w hw _
    exact ((hbg i sign j z hz).2 l sign' j' α w hw).trans (by nlinarith)
  · intro l w hw
    exact ((hbg i sign j z hz).1 l w hw).trans (by nlinarith)
  · intro r hr hj w hw
    have hzr : z ∈ ((T.test i).geometry.room sign r.band).domain := by simpa [hj] using hz
    have hbackground := chartBackground_of_evaluation (X.jet array) X.nodes_pos (Ev i)
      sign r.band z hzr
    have hinput := flagScales_input_eq_scale X.extension (T.test i) hzr hbackground
    rw [hnorm, X.normalization_jet_eq array (Ev i) sign r w hzr]
    have hbound := (X.normalization_logJetBound r N).choose_spec.2 s hs ((T.test i).input z)
      (by
        have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
          funext l
          simp [complexOrdinaryPart, PacketTest.input]
        rw [hord]
        exact (X.boxRoom_sub (hbox i sign j z hz)).1.2)
      (fun l hrl => by rw [hinput l]; exact hscale sign r.band l hrl hzr)
      w (Finset.le_sup hw)
    exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_right (hKn r hr) hs) (hKn r hr))

/-- A uniform bound for terminal ordinary jets supplies numerical scalar domination.
A common coefficient is chosen before the scale cost, which may be negative.
Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:291–312,407–429`. -/
private theorem charge_scaleDomination_of_terminalBound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (B : DifferentiatedPacketBounds T Ev)
    (hnorm : B.normalization = (fun i sign r _ => chartNormalization (Ev i) sign r))
    (hbox : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (T.test i).ordinary.value z ∈ X.boxRoom)
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (Kbg Kt : ℝ) (hKbg : 0 ≤ Kbg)
    (hbg : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (∀ l w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).background sign j l).jet w z) ≤ Kbg) ∧
      ∀ l sign' (j' : Fin m) (α : Space j'.val) w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet w z) ≤ Kbg)
    (hterminal : ∀ i sign α, α.1 = Fin.last m → R.RequestedMainLabel sign α →
      ∀ w ∈ R.derivatives, ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet w z) ≤ Kt) :
    NumericalChartFrameScaleDomination T B := by
  obtain ⟨Kc, hKc, hcut⟩ := charge_cutoff_factors X array T Ev B hnorm hbox hdom Kbg Kt hbg hterminal
  obtain ⟨Kj, hKj, hjoin⟩ := charge_join_scaleDomination X array T Ev hbox Kbg hKbg
    (fun i sign j l w hw z hz => (hbg i sign j z hz).1 l w hw)
    (fun i sign j α l _ w hw z hz => (hbg i sign j z hz).2 l sign j α w hw)
  let K₀ := max Kc Kj
  have hK₀ : 0 ≤ K₀ := zero_le_one.trans (hKc.trans (le_max_left _ _))
  refine ⟨K₀, K₀, hK₀, hK₀, ?_, ?_⟩
  · intro i sign j z V hz _hready hscale _henter
    have hs : 0 ≤ V := by
      have hh := hscale sign j j le_rfl hz
      have hlog : 0 ≤ logPlusNorm (((T.test i).geometry.determination sign j).scale j z) :=
        Real.log_nonneg (le_max_left _ _)
      linarith [abs_nonneg (((T.test i).geometry.determination sign j).scale j z).re]
    have hraise : Kc * V + Kc ≤ K₀ * V + K₀ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) (le_max_left _ _)
    obtain ⟨hr, hbr, hbb, hn⟩ := hcut i sign j z V hz hscale
    exact ⟨fun sign' α use w hw hd => by
        have hdom : z ∈ (Ev i).domain sign' α := by
          unfold PacketEvaluation.lossDomain at hd
          split_ifs at hd with h
          · exact hd.2
          · exact hd
        exact (hr sign' α use w hw hdom).trans hraise,
      fun sign' j' α l hl w hw _ hd => (hbr sign' j' α l hl w hw hd).trans hraise,
      fun l w hw => (hbb l w hw).trans hraise,
      fun r hr hj w hw => (hn r hr hj w hw).trans hraise⟩
  · intro i j₀ z V _hready hscale _henter
    have hraise : ∀ sign (l : Fin m), j₀ < l →
        z ∈ ((T.test i).geometry.room sign l).domain → Kj * V + Kj ≤ K₀ * V + K₀ := by
      intro sign l hj hz
      have hh := hscale sign l l hj le_rfl hz
      have hlog : 0 ≤ logPlusNorm (((T.test i).geometry.determination sign l).scale l z) :=
        Real.log_nonneg (le_max_left _ _)
      have hs : 0 ≤ V := by
        linarith [abs_nonneg (((T.test i).geometry.determination sign l).scale l z).re]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hs) (le_max_right _ _)
    obtain ⟨hr, hbr, hbb, hsc⟩ := hjoin i j₀ z V hscale
    exact ⟨fun sign l α hj hl w hw hz hd =>
        (hr sign l α hj hl w hw hz hd).trans (hraise sign l hj hz),
      fun sign l α l' hj hl w hw hz use hd =>
        (hbr sign l α l' hj hl w hw hz use hd).trans (hraise sign l hj hz),
      fun sign l l' hj w hw hz => (hbb sign l l' hj w hw hz).trans (hraise sign l hj hz),
      fun sign l l' hj hll hz => (hsc sign l l' hj hll hz).trans (hraise sign l hj hz)⟩

/-- Empty source lists can be chosen for a charge chart while preserving its estimates.
Source: `08-mixed.tex:438–517,1138–1225`; `04-calculus.tex:90–158`. -/
private theorem charge_remove_sources (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)}
    (B : DifferentiatedPacketBounds T Ev) :
    ∃ B' : DifferentiatedPacketBounds T Ev,
      B'.threshold = B.threshold ∧ B'.constant = B.constant ∧
      B'.normalization = (fun i sign r _ => chartNormalization (Ev i) sign r) ∧
      B'.sourceCount = 0 ∧ NumericalChartFrameEnteringCosts T B' := by
  have hbg : ∀ (l : Fin m) (α : PacketLabel m) r,
      AnalyticOnNhd ℂ ((flagBackgroundRaw X.extension l α).value r)
        ((flagBackgroundRaw X.extension l α).domain r) := by
    intro l α r
    change AnalyticOnNhd ℂ
      (fun x => if α.2 = 0 then X.extension.background (complexOrdinaryPart x) l else 0)
      {x | complexOrdinaryPart x ∈ X.extension.domain}
    split_ifs
    · exact analyticOnNhd_comp_complexOrdinaryPart (X.extension.background_analytic l)
    · exact analyticOnNhd_const
  have hz : ∀ i sign j a, RequestedSourceObject R sign j a →
      ∀ w ∈ R.derivatives, ∀ direction z, z ∈ (T.test i).sourceRegion B.threshold sign j a →
        liftedDefect (a.evaluation (Ev i)) w direction z = 0 := by
    intro i sign j a ha w hw direction z hz
    have admitted := (B.sources i sign j a ha w hw direction).atom_domain hz
    have room := BandRoom.belowSide_subset_domain _ hz.1.1
    rcases ha with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
    · exact analyticDefect_on_domain ((Ev i).raw sign ⟨j.castSucc, α⟩)
        (X.raw_analytic_on_representatives array sign ⟨j.castSucc, α⟩) ((Ev i).domain_open _ _)
        sign j room admitted w direction
    · exact analyticDefect_on_domain ((Ev i).background sign j l) (hbg l ⟨j.castSucc, 0⟩)
        ((T.test i).geometry.room sign j).isOpen_domain sign j room admitted w direction
    · exact analyticDefect_on_domain ((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩)
        (hbg l ⟨j.castSucc, α⟩) ((Ev i).backgroundRawDomain_open _ _ _)
        sign j room admitted w direction
  obtain ⟨B', hH, hK, hnorm, hcount⟩ := B.exists_without_sources_on_region hz
  obtain ⟨B'', hH', hK', hnorm', hcount'⟩ :=
    B'.exists_normalization_of_sourceCount_zero hcount
      (fun i sign r _ => chartNormalization (Ev i) sign r)
  exact ⟨B'', hH'.trans hH, hK'.trans hK, hnorm', hcount',
    numericalChartFrameEnteringCosts_of_sourceCount_zero T B'' hcount'⟩

/-- The raw room estimate is unchanged by stronger numerical controls and a smaller ordinary room.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,101–127`. -/
private theorem charge_overlay_roomGrowth (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R O : PacketRequest m n k b)
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i)) :
    RawRoomGrowth (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E' := by
  let R₂ : PacketRequest m n k b := { R with
    taylorOrder := O.taylorOrder
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  let P := (X.plan array R).working.frameOverlay O
  let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hp : (X.plan array R₂).working =
      { (X.plan array R).working with
        taylorOrder := O.taylorOrder
        backstep := O.backstep
        backstep_positive := O.backstep_positive } := rfl
  have hWP : (X.plan array R₂).working.Refines P := by
    rw [hp]
    rcases hO with ⟨_, hj, _, _, hs, he, _, _, hjet, _, _, hsmall, hlarge, hreq⟩
    exact ⟨Subset.rfl, hj, Subset.rfl, fun _ hu => hu, hs, he, fun _ ht => ht,
      Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge, hreq⟩
  have hTaylor : (X.plan array R₂).working.taylorOrder = P.taylorOrder := by
    rw [hp]
    rfl
  have hback : (X.plan array R₂).working.backstep = P.backstep := by rw [hp]; rfl
  let U := Tp.weaken hWP hTaylor
  let seedU := fun i => (seed i).weaken hWP
  let EU := fun i => (E' i).weaken hWP
  have hEU : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (U.test i)
      (seedU i) (EU i) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  obtain ⟨K₀, H₀, hK₀, hH₀, hg⟩ := X.roomGrowth array R₂ U seedU EU hEU
  refine ⟨K₀, H₀, hK₀, hH₀, ?_⟩
  intro i sign j α hl w hw z hz admitted hr
  have hl' : (X.plan array R₂).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ := by
    rw [hp]
    exact hl
  have hw' : w ∈ (X.plan array R₂).working.derivatives := by
    rw [hp]
    exact hw
  exact hg i sign j α hl' w hw' z hz admitted hr

/-- The transitions of an overlay use the same truncations as the plan at its Taylor order.
Source: `08-mixed.tex:345–517,1138–1225`; `04-calculus.tex:95–127,245–313`. -/
private theorem charge_overlay_transitions (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (X.plan array R).comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed) :
    ∃ tr : ∀ t ∈ ((X.plan array R).working.frameOverlay O).transitions,
        PrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
          t.sign t.band t.prefixValues t.budget,
      EventuallyInThreshold (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
        fun K H => ∀ t ht,
          ∃ U : UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
            E' t H K, U.truncation = tr t ht := by
  let R₂ : PacketRequest m n k b := { R with
    taylorOrder := O.taylorOrder
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  let P := (X.plan array R).working.frameOverlay O
  let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hp : (X.plan array R₂).working =
      { (X.plan array R).working with
        taylorOrder := O.taylorOrder
        backstep := O.backstep
        backstep_positive := O.backstep_positive } := rfl
  have hWP : (X.plan array R₂).working.Refines P := by
    rw [hp]
    rcases hO with ⟨_, hj, _, _, hs, he, _, _, hjet, _, _, hsmall, hlarge, hreq⟩
    exact ⟨Subset.rfl, hj, Subset.rfl, fun _ hu => hu, hs, he, fun _ ht => ht,
      Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge, hreq⟩
  have hTaylor : (X.plan array R₂).working.taylorOrder = P.taylorOrder := by
    rw [hp]
    rfl
  have hwords : P.derivatives ⊆ (X.plan array R₂).working.derivatives := by
    rw [hp]
    exact Subset.rfl
  have htrans : ∀ t, t ∈ P.transitions → t ∈ (X.plan array R₂).working.transitions := by
    intro t ht
    rw [hp]
    exact ht
  let tr := fun t ht => (X.plan array R₂).truncation t (htrans t ht)
  have hback : (X.plan array R₂).working.backstep = P.backstep := by rw [hp]; rfl
  let U := Tp.weaken hWP hTaylor
  let seedU := fun i => (seed i).weaken hWP
  let EU := fun i => (E' i).weaken hWP
  have hEU : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (U.test i)
      (seedU i) (EU i) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hcov : U.Covers (X.plan array R₂).comparisons := hT
  have windowU : PacketFamilyCoverage U seedU := by
    obtain ⟨H, expr, covered⟩ := window
    exact ⟨H, expr, covered⟩
  obtain ⟨K₀, H₀, hH₀, hevent⟩ :=
    X.eventualTransitions_of_cases array R₂ U seedU EU harray hcov hEU windowU
  refine ⟨tr, K₀, H₀, hH₀, ?_⟩
  intro K H hK hH t ht
  obtain ⟨V, hV⟩ := hevent K H hK hH t (htrans t ht)
  obtain ⟨V', hV'⟩ := V.exists_unweaken Tp E' hWP hTaylor hwords hback
  exact ⟨V', hV'.trans hV⟩

/-- Overlay evaluations have differentiated bounds safe on every ready column, with no sources
and the canonical normalization formulas.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112,149–204`. -/
private theorem charge_overlay_bounds (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (X.plan array R).comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed) :
    ∃ B : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      B.normalization = (fun i sign r _ => chartNormalization (E' i) sign r) ∧
      B.sourceCount = 0 ∧
      NumericalChartFrameEnteringCosts (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) B ∧
      ∀ i u, (T.test i).path.start < u → B.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) B.threshold B.constant u := by
  let P := (X.plan array R).working.frameOverlay O
  let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hlarge : O.ordinary.larger ⊆ (X.plan array R).working.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbox : P.ordinary.larger ⊆ X.boxRoom := by
    intro x hx
    exact (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
      (X.germ_mem_planRoom array _) (hlarge hx)).1
  have hroom : P.ordinary.larger ⊆ X.extension.domain := by
    intro x hx
    exact (X.boxRoom_sub (hbox hx)).1.1.1.1.1
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
      (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
      P.derivatives
    refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
    exact (X.boxRoom_sub (hbox hx)).1.2
  obtain ⟨tr, htr⟩ := charge_overlay_transitions X array harray R O hO T hT seed E' hE window
  obtain ⟨B, hBtr, hEvery, cover⟩ := exists_rawPacketBounds_planned_everyColumn_with Tp E'
    (fun i sign r _ => chartNormalization (E' i) sign r) tr (eventually_scale_large Tp)
    (eventualGrowth_of_roomGrowth Tp E' (charge_overlay_roomGrowth X array R O hO T seed E' hE))
    htr (X.eventualSources_anyRequest array Tp seed E' hE window) _ window.event
  let bt := fun l sign j t (_ : t ∈ P.transitions) (_ : t.Matches sign j 0) =>
    sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget
  obtain ⟨D', _, _, hsafe⟩ := exists_chartBounds_of_rawBounds (X.jet array) X.nodes_pos
    Tp seed E' hE hroom hjets B cover bt
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (by intro l sign j t ht hm a ha; exact ((bt l sign j t ht hm).exact_terms a).mp ha |>.2)
  obtain ⟨D'', hH, hK, hnorm, hcount, henter⟩ := charge_remove_sources X array Tp D'
  refine ⟨D'', hnorm, hcount, henter, ?_⟩
  intro i u hstart hready
  rw [hH, hK]
  exact hsafe hEvery i u hstart (hH ▸ hready)

/-- Terminal ordinary jets are uniformly bounded on the retained domains of a planned overlay.
Source: `08-mixed.tex:438–517,1138–1225`; `03-separation.tex:91–112`;
`04-calculus.tex:90–158,245–313`. -/
private theorem charge_terminal_logBound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ Kt : ℝ, ∀ i sign α, α.1 = Fin.last m →
      ((X.plan array R).working.frameOverlay O).RequestedMainLabel sign α →
      ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
      ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet w z) ≤ Kt := by
  exact X.terminal_requested_logBound_on_overlay array harray R O hO T Ev hdom

/-- **Column certificates of a charge chart** on every controlled family of every request refined by
its plans, at the frame overlay: every ready column after the path start safe, with bounds carrying
their cross control.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112,149–204`. -/
theorem MixedChargeChart.chartColumnStructure (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array) :
    NumericalChartColumnStructure (X.jet array) X.nodes_pos (X.plan array) := by
  classical
  intro R O hO ι T hT _hrooms Ev hEv
  let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let P := (X.plan array R).working.frameOverlay O
  have hlarge : O.ordinary.larger ⊆ (X.plan array R).working.ordinary.larger :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbox : ∀ i sign j z, z ∈ ((Tp.test i).geometry.room sign j).domain →
      (Tp.test i).ordinary.value z ∈ X.boxRoom := by
    intro i sign j z hz
    exact (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
      (X.germ_mem_planRoom array _) (hlarge ((Tp.test i).room_ordinary_range hz).2)).1
  have hroom : P.ordinary.larger ⊆ X.extension.domain := by
    intro x hx
    exact (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
      (X.germ_mem_planRoom array _) (hlarge hx)).1).1.1.1.1.1
  let R₂ : PacketRequest m n k b := { R with
    taylorOrder := O.taylorOrder
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  have hp : (X.plan array R₂).working =
      { (X.plan array R).working with
        taylorOrder := O.taylorOrder
        backstep := O.backstep
        backstep_positive := O.backstep_positive } := rfl
  have hWP : (X.plan array R₂).working.Refines P := by
    rw [hp]
    rcases hO with ⟨_, hj, _, _, hs, he, _, _, hjet, _, hb, hsmall, hlarge, hreq⟩
    exact ⟨Subset.rfl, hj, Subset.rfl, fun _ hu => hu, hs, he, fun _ ht => ht,
      Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge, hreq⟩
  have hTaylor : (X.plan array R₂).working.taylorOrder = P.taylorOrder := by
    rw [hp]
    rfl
  let U := Tp.weaken hWP hTaylor
  obtain ⟨H, listed, raw⟩ := X.coverage array R₂ U.commonBound
    (max U.bufferBound U.polylogBound) U.geometry_error
  have hc : ∀ i, ChartCovered (X.jet array) (Tp.test i) H :=
    fun i => RequestBoundsRestriction.chartRawCovered_unweaken (Tp.test i) hWP
      (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl)
      (raw (U.test i).errorFromStart
        (RequestBoundsRestriction.chartRooms_weaken hWP
          (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
            (_hrooms i))) (U.geometry_bound i)
        ((U.buffer_bound i).trans (le_max_left _ _))
        ((U.polylog_bound i).trans (le_max_right _ _)) (U.errorFromStart_error_le i))
  obtain ⟨whole, lift, _, hwhole⟩ := exists_chartSeed_of_coverage
    (X.jet array) X.nodes_pos Tp Ev H listed hc hroom (X.raw_domain_retag array)
  choose seed hseedLift _terminal preserve hseedDom using
    fun i => (whole i).exists_raw_domains_in_retained_rooms_window
  have window : PacketFamilyCoverage Tp seed := by
    obtain ⟨H₀, expr, cover⟩ := hwhole
    exact ⟨H₀, expr, fun i z time => preserve i z (cover i z time)⟩
  choose E' hE using fun i => exists_chartReevaluation (X.jet array) X.nodes_pos (Tp.test i)
    (seed i) (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
  have hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((Tp.test i).geometry.room sign' j).domain := by
    intro i sign α z hz
    rw [(hE i).domain] at hz
    exact hseedDom i sign α z hz
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
      (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
      P.derivatives
    refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
    exact (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
      (X.germ_mem_planRoom array _) (hlarge hx)).1).1.2
  obtain ⟨Kbg, hKbg, hbg⟩ := X.background_logBound array Tp seed E' hE hroom hjets
  obtain ⟨Kt, ht⟩ := charge_terminal_logBound X array harray R O hO T E' (by
    intro i sign α z hz
    obtain ⟨s, j, hj, hz'⟩ := hdom i sign α z hz
    exact ⟨s, j, hj, (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz'⟩)
  obtain ⟨B, hnorm, hcount, henter, hsafe⟩ := charge_overlay_bounds X array harray R O hO T hT seed E' hE window
  refine Or.inl ⟨E', ?_, ?_, B, ⟨henter, ?_⟩, ?_, hsafe⟩
  · intro i
    exact (hE i).lift.trans ((hseedLift i).trans (lift i))
  · intro i
    exact ⟨(hEv i).1, fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩
  · exact charge_scaleDomination_of_terminalBound X array Tp E' B hnorm hbox hdom Kbg Kt hKbg hbg ht
  · intro src
    have hzero : B.toUniformPacketBounds.sourceCount = 0 := hcount
    have hc := B.toUniformPacketBounds.source_count src.member src.sign src.band src.atom
      src.requested src.word src.word_requested src.direction
    rw [hzero] at hc
    have hi := src.index.isLt
    omega

#print axioms MixedChargeChart.chartColumnStructure

end Hilbert16.MixedLayers
