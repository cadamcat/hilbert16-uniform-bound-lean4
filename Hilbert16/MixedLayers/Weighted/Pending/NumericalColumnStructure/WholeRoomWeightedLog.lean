import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
/-!
# Bin-modulus logarithm regularity and oscillation for weighted chart partitions

Source: `08-mixed.tex:664–675,1138–1225`; `04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem weightedLog_scaleStep_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi
    rw [congrFun (Function.iterate_succ_apply' (flagScaleStep F B X) (d + 1) 0) i,
      congrFun (Function.iterate_succ_apply' (flagScaleStep F B X) d 0) i]
    by_cases hfree : i ∈ Set.range F.freeNode
    · simp [flagScaleStep, hfree]
    · simp only [flagScaleStep, dite_eq_right hfree]
      refine congrArg Complex.exp (congrArg (· + B i) (Finset.sum_congr rfl fun j _ => ?_))
      by_cases hji : j ≤ i
      · simp [F.triangular i j hji]
      · have hval : i.val < j.val := Fin.not_le.mp hji
        rw [ih j (by omega)]

theorem MixedWeightedChart.binModulus_eq_exp_weightLog (X : MixedWeightedChart word A)
    (y : ComplexSpace (n + k)) :
    binModulus X.extension X.binNode y = Real.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
        X.baseExtension.background (complexOrdinaryPart y) X.binNode).re := by
  have hfixed : flagScaleStep F (X.baseExtension.background (complexOrdinaryPart y))
      (complexFreePart y) (flagScaleVector F (X.baseExtension.background (complexOrdinaryPart y))
        (complexFreePart y)) X.binNode =
      flagScaleVector F (X.baseExtension.background (complexOrdinaryPart y))
        (complexFreePart y) X.binNode := by
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using
      weightedLog_scaleStep_stable F (X.baseExtension.background (complexOrdinaryPart y))
        (complexFreePart y) m X.binNode (by omega)
  have hdep : flagScales X.baseExtension y X.binNode = Complex.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
        X.baseExtension.background (complexOrdinaryPart y) X.binNode) := by
    have h1 : flagScales X.baseExtension y X.binNode =
        flagScaleStep F (X.baseExtension.background (complexOrdinaryPart y))
          (complexFreePart y) (flagScaleVector F (X.baseExtension.background (complexOrdinaryPart y))
            (complexFreePart y)) X.binNode := hfixed.symm
    rw [h1]
    simp only [flagScaleStep, dite_eq_right X.bin_dependent, flagScales]
  rw [show binModulus X.extension X.binNode y = ‖flagScales X.baseExtension y X.binNode‖ from rfl,
    hdep]
  exact Complex.norm_exp _

theorem MixedWeightedChart.analyticOnNhd_weightLog (X : MixedWeightedChart word A) :
    AnalyticOnNhd ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
        X.baseExtension.background (complexOrdinaryPart y) X.binNode)
      {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
  have hord : AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y)
      {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := fun x _ =>
    AnalyticAt.pi fun j => (ContinuousLinearMap.proj (Fin.castAdd k j) :
      ComplexSpace (n + k) →L[ℂ] ℂ).analyticAt x
  refine AnalyticOnNhd.add (Finset.analyticOnNhd_fun_sum Finset.univ fun l _ =>
    analyticOnNhd_const.mul (analyticOnNhd_flagScales X.baseExtension l)) ?_
  exact (X.baseExtension.background_analytic X.binNode).comp hord fun _ hx => hx

theorem MixedWeightedChart.isOpen_binAnnulus_aux (X : MixedWeightedChart word A) (p : ℤ) :
    IsOpen (X.binAnnulus p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hcont : Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have hOrd := (X.extension.domain_open.preimage hcont).mem_nhds hx.1
  have hsc := (analyticOnNhd_flagScales X.extension X.binNode x hx.1).continuousAt
  have hmod : ContinuousAt (fun y => binModulus X.extension X.binNode y) x :=
    continuous_norm.continuousAt.comp hsc
  filter_upwards [hOrd, hmod.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2)] with y hy1 hy2
  exact ⟨hy1, hy2⟩

theorem MixedWeightedChart.contDiffOn_weight_binAnnulus (X : MixedWeightedChart word A)
    (q p : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (X.binAnnulus p) := by
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hxbase : complexOrdinaryPart x ∈ X.baseExtension.domain := hx.1.1
  have hlog := X.analyticOnNhd_weightLog x hxbase
  have hlogRe := (Complex.reCLM.analyticAt _).comp (hlog.restrictScalars (𝕜 := ℝ))
  have hmodAt : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => binModulus X.extension X.binNode y) x := by
    rw [show (fun y => binModulus X.extension X.binNode y) =
      fun y => Real.exp (((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re) from
        funext X.binModulus_eq_exp_weightLog]
    exact (analyticAt_rexp.comp hlogRe).contDiffAt
  have hpos : 0 < binModulus X.extension X.binNode x :=
    lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (p - 1)) hx.2.1
  have hbinAt := (contDiffOn_binWeight q).contDiffAt (isOpen_Ioi.mem_nhds hpos)
  have hcastAt := Complex.ofRealCLM.contDiff.contDiffAt.comp x (hbinAt.comp x hmodAt)
  have heqW : (fun y => (X.weight q y : ℂ)) =
      (Complex.ofRealCLM ∘ binWeight q ∘ fun y => binModulus X.extension X.binNode y) := by
    funext y; rfl
  rw [heqW]
  exact hcastAt.contDiffWithinAt

private theorem weightedLog_background_lipschitz (X : MixedWeightedChart word A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ComplexSpace n,
      x ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) →
      y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) →
      ‖X.baseExtension.background y X.binNode - X.baseExtension.background x X.binNode‖ ≤
        L * ‖y - x‖ := by
  classical
  let center : ComplexSpace n := fun q => (b q : ℂ)
  let U : Set (ComplexSpace n) := Metric.ball center (4 * X.radius)
  have hUsub : U ⊆ X.baseExtension.domain := fun q hq => (X.ball_inside hq).1.1.1
  have hclosed : Metric.closedBall center (3 * X.radius) ⊆ U := fun q hq =>
    Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hq, X.radius_pos])
  let f : ComplexSpace n → ℂ := fun q => X.baseExtension.background q X.binNode
  have hcf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    ((AnalyticOnNhd.restrictScalars (𝕜 := ℝ)
      (X.baseExtension.background_analytic X.binNode)).mono hUsub).contDiffOn_of_completeSpace
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hcf.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall center (3 * X.radius)).exists_bound_of_continuousOn
    (hfd.continuousOn.norm.mono hclosed)
  let L : ℝ := max 0 M
  refine ⟨L, le_max_left 0 M, fun x y hx hy => ?_⟩
  have hdiff : ∀ q ∈ Metric.ball center (2 * X.radius), DifferentiableAt ℝ f q := fun q hq =>
    (hcf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
      (by linarith [Metric.mem_ball.mp hq, X.radius_pos])))).differentiableAt (by simp)
  have hbnd : ∀ q ∈ Metric.ball center (2 * X.radius), ‖fderiv ℝ f q‖ ≤ L := fun q hq => by
    have hqC : q ∈ Metric.closedBall center (3 * X.radius) :=
      Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hq, X.radius_pos])
    have hb : ‖fderiv ℝ f q‖ ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM q hqC
    exact hb.trans (le_max_right 0 M)
  exact (convex_ball center (2 * X.radius)).norm_image_sub_le_of_norm_fderiv_le hdiff hbnd hx hy

theorem MixedWeightedChart.weightLog_oscillation_unit (X : MixedWeightedChart word A)
    (j : Fin m) (hbin : j.val < X.binLimit) :
    ∃ Cpt ε : ℝ, 1 ≤ Cpt ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x₀ : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
        ∀ y : ComplexSpace (n + k), ‖y - x₀‖ < ε / (Cpt * W) ^ (m + 1) →
          ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l +
              X.baseExtension.background (complexOrdinaryPart y) X.binNode) -
            (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l +
              X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ ≤ 1 := by
  classical
  obtain ⟨Cpt, hCpt, hmotion⟩ := X.point_motion
  obtain ⟨Lbg, hLbg, hbg⟩ := weightedLog_background_lipschitz X
  let coeffSum : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  have hcs0 : 0 ≤ coeffSum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := 1 / (coeffSum + Lbg + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine ⟨Cpt, ε, hCpt, hε, hε1, fun x₀ W hW hOrd hscales y hy => ?_⟩
  have hden : 1 ≤ (Cpt * W) ^ (m + 1) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCpt hW)
  have hpt := hmotion j W ε hW hε hε1 x₀ y hOrd hscales hy
  have hOrdX₂ : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
    Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hOrd, X.radius_pos])
  have hOrdY₂ : complexOrdinaryPart y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
    Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hpt.2.1, X.radius_pos])
  have hrow : ∀ l : Fin m, ‖(F.coefficient X.binNode l : ℂ) *
      (flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l)‖ ≤
      |F.coefficient X.binNode l| * ε := fun l => by
    by_cases hz : F.coefficient X.binNode l = 0
    · simp [hz]
    · have hjl : j ≤ l := by
        by_contra hnot
        have hlj : l.val < j.val := Fin.not_le.mp hnot
        exact hz (X.bin_row_later l (by omega))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hpt.2.2.2.2 l hjl) (abs_nonneg _)
  have hsumDiff : ‖(∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
      ∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l‖ ≤ coeffSum * ε := by
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => by
      simpa [mul_sub] using hrow l).trans_eq (Finset.sum_mul _ _ _).symm)
  have hordLip : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ ‖y - x₀‖ := by
    rw [show complexOrdinaryPart y - complexOrdinaryPart x₀ = complexOrdinaryPart (y - x₀) from
      funext fun q => rfl, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun q => norm_le_pi_norm (y - x₀) (Fin.castAdd k q)
  have hyε : ‖y - x₀‖ ≤ ε := hy.le.trans (div_le_self hε.le hden)
  have hbgDiff : ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
      X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lbg * ε :=
    (hbg _ _ hOrdX₂ hOrdY₂).trans (mul_le_mul_of_nonneg_left (hordLip.trans hyε) hLbg)
  have htot : (coeffSum + Lbg) * ε ≤ 1 := by
    dsimp [ε]; rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  rw [show (∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode) -
    (∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l +
      X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) =
    ((∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
      ∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
    (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
      X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hsumDiff hbgDiff).trans
    (by rw [← add_mul]; exact htot))

end Hilbert16.MixedLayers
