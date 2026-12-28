import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.BinLog
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Small motion of the bin logarithm -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem background_lipschitz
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

theorem ordinaryPart_lipschitz
    (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart y - complexOrdinaryPart x‖ ≤ ‖y - x‖ := by
  have heq : complexOrdinaryPart y - complexOrdinaryPart x =
      complexOrdinaryPart (y - x) := by
    funext q
    simp [complexOrdinaryPart]
  rw [heq, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro q
  exact norm_le_pi_norm (y - x) (Fin.castAdd k q)

theorem weightLog_oscillation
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
  obtain ⟨Lbg, hLbg, hbg⟩ := background_lipschitz X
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
      _ ≤ ‖x₀ - y‖ := ordinaryPart_lipschitz y x₀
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

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
