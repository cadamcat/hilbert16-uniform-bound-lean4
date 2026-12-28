import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Analytic whole-cluster contributions

On its cluster domain the normalized contour integral of a whole collision
cluster is analytic in the clock and the independent detuning.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditivePrimitives

private def toCS : (ℂ × ℂ) →L[ℂ] ComplexSpace 2 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => ContinuousLinearMap.fst ℂ ℂ ℂ
    | 1 => ContinuousLinearMap.snd ℂ ℂ ℂ

private def fromCS : ComplexSpace 2 →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))

@[simp] private lemma fromCS_toCS (p : ℂ × ℂ) : fromCS (toCS p) = p := by
  ext <;> rfl

private def circlePt (radius : ℝ) (t : ℝ) : ℂ :=
  (radius : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private lemma norm_circlePt (radius : ℝ) (hr : 0 ≤ radius) (t : ℝ) :
    ‖circlePt radius t‖ = radius := by
  dsimp [circlePt]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_circlePt (radius : ℝ) :
    Continuous (circlePt radius) := by
  unfold circlePt
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact continuous_const.mul Complex.continuous_ofReal

private lemma clusterFactor_ne_zero {r : ℕ} {cost : MixedCostList r} {c₀ ν radius : ℝ}
    {x : ℂ × ℂ} (hx : x ∈ mixedClusterDomain cost c₀ ν radius) (t : ℝ)
    {j : Fin (r + 1)} (hj : j ∈ mixedCollisionCluster cost c₀ ν) :
    circlePt radius t + ((cost j).2 : ℂ) * x.2 ≠ 0 := by
  have hr : 0 < radius := hx.2.1
  have hcond := hx.2.2 j
  rw [mixedCollisionCluster, Finset.mem_filter] at hj
  simp only [hj.2, ↓reduceIte] at hcond
  intro heq
  have h1 : circlePt radius t = -(((cost j).2 : ℂ) * x.2) := eq_neg_of_add_eq_zero_left heq
  have h2 : ‖circlePt radius t‖ = ‖((cost j).2 : ℂ) * x.2‖ := by
    rw [h1, norm_neg]
  rw [norm_circlePt radius hr.le t] at h2
  linarith
private lemma outsideFactor_ne_zero {r : ℕ} {cost : MixedCostList r} {c₀ ν radius : ℝ}
    {x : ℂ × ℂ} (hx : x ∈ mixedClusterDomain cost c₀ ν radius) (t : ℝ)
    {j : Fin (r + 1)} (hj : j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν) :
    circlePt radius t / x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (x.2 / x.1) ≠ 0 := by
  have hx1 : x.1 ≠ 0 := hx.1
  have hr : 0 < radius := hx.2.1
  have hcond := hx.2.2 j
  have hne : mixedMainCost cost c₀ j ≠ ν := by
    intro heq
    have : j ∈ mixedCollisionCluster cost c₀ ν := by
      rw [mixedCollisionCluster, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq⟩
    rw [Finset.mem_sdiff] at hj
    exact hj.2 this
  simp only [hne, ↓reduceIte] at hcond
  intro heq
  have hmul : (circlePt radius t / x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (x.2 / x.1)) * x.1 = 0 := by
    rw [heq, zero_mul]
  have hdistrib : (circlePt radius t / x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (x.2 / x.1)) * x.1 =
      circlePt radius t + (((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2) := by
    calc (circlePt radius t / x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (x.2 / x.1)) * x.1
      _ = (circlePt radius t / x.1) * x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * (x.2 / x.1) * x.1 := by ring
      _ = circlePt radius t + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2 := by
        rw [div_mul_cancel₀ _ hx1]
        congr 1
        rw [mul_assoc, div_mul_cancel₀ _ hx1]
      _ = circlePt radius t + (((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2) := by ring
  rw [hdistrib] at hmul
  have h1 : circlePt radius t = -(((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2) :=
    eq_neg_of_add_eq_zero_left hmul
  have h2 : ‖circlePt radius t‖ = ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖ := by
    rw [h1, norm_neg]
  rw [norm_circlePt radius hr.le t] at h2
  linarith

private lemma isOpen_mixedClusterDomain {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ) :
    IsOpen (mixedClusterDomain cost c₀ ν radius) := by
  by_cases hr : 0 < radius
  · have hx1 : IsOpen {x : ℂ × ℂ | x.1 ≠ 0} := by
      exact isOpen_compl_singleton.preimage continuous_fst
    have hj : ∀ j : Fin (r + 1), IsOpen {x : ℂ × ℂ |
        if mixedMainCost cost c₀ j = ν then ‖((cost j).2 : ℂ) * x.2‖ < radius else
          radius < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖} := by
      intro j
      split_ifs with heq
      · exact isOpen_Iio.preimage (continuous_const.mul continuous_snd).norm
      · exact isOpen_Ioi.preimage ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).norm
    have hall : IsOpen (⋂ j : Fin (r + 1), {x : ℂ × ℂ |
        if mixedMainCost cost c₀ j = ν then ‖((cost j).2 : ℂ) * x.2‖ < radius else
          radius < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖}) :=
      isOpen_iInter_of_finite hj
    have heq_set : mixedClusterDomain cost c₀ ν radius =
        {x : ℂ × ℂ | x.1 ≠ 0} ∩ (⋂ j : Fin (r + 1), {x : ℂ × ℂ |
          if mixedMainCost cost c₀ j = ν then ‖((cost j).2 : ℂ) * x.2‖ < radius else
            radius < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖}) := by
      ext x
      simp only [mixedClusterDomain, hr, true_and, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [heq_set]
    exact hx1.inter hall
  · have heq_empty : mixedClusterDomain cost c₀ ν radius = ∅ := by
      ext x
      simp only [mixedClusterDomain, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, hrad, -⟩
      exact hr hrad
    rw [heq_empty]
    exact isOpen_empty

private def clusterIntegrand {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ)
    (t : ℝ) (w : ComplexSpace 2) : ℂ :=
  let z := circlePt radius t
  let x1 := w 0
  let x2 := w 1
  z * (Complex.exp z * mixedOutsideCluster cost c₀ ν (z / x1) (x2 / x1) /
    (∏ j ∈ mixedCollisionCluster cost c₀ ν, (z + ((cost j).2 : ℂ) * x2)))

private lemma clusterIntegrand_eval (r : ℕ) (cost : MixedCostList r) (c₀ ν radius : ℝ)
    (x : ℂ × ℂ) :
    normalizedCircleIntegral radius (fun z =>
      Complex.exp z * mixedOutsideCluster cost c₀ ν (z / x.1) (x.2 / x.1) /
        (∏ j ∈ mixedCollisionCluster cost c₀ ν, (z + ((cost j).2 : ℂ) * x.2))) =
    ∫ t in (0 : ℝ)..1, clusterIntegrand cost c₀ ν radius t (toCS x) := by
  rfl

private lemma preimage_toCS_U {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ) :
    toCS ⁻¹' (fromCS ⁻¹' (mixedClusterDomain cost c₀ ν radius)) =
      mixedClusterDomain cost c₀ ν radius := by
  ext p
  simp only [mem_preimage, fromCS_toCS]

private lemma prefactor_analytic (ν : ℝ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ => Complex.exp (-(ν : ℂ) * x.1) * x.1 ^ k) univ := by
  intro x _
  have hfst : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1) x := analyticAt_fst
  have hexp : AnalyticAt ℂ (fun x : ℂ × ℂ => Complex.exp (-(ν : ℂ) * x.1)) x := by
    exact (analyticAt_const.mul hfst).cexp'
  have hpow : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1 ^ k) x := hfst.pow k
  exact hexp.mul hpow

private lemma clusterIntegrand_analytic {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (clusterIntegrand cost c₀ ν radius t)
      (fromCS ⁻¹' (mixedClusterDomain cost c₀ ν radius)) := by
  intro t ht w hw
  have hx : fromCS w ∈ mixedClusterDomain cost c₀ ν radius := hw
  have hx1 : w 0 ≠ 0 := hx.1
  have hw0 : AnalyticAt ℂ (fun w' : ComplexSpace 2 => w' 0) w :=
    (ContinuousLinearMap.proj (0 : Fin 2) : ComplexSpace 2 →L[ℂ] ℂ).analyticAt w
  have hw1 : AnalyticAt ℂ (fun w' : ComplexSpace 2 => w' 1) w :=
    (ContinuousLinearMap.proj (1 : Fin 2) : ComplexSpace 2 →L[ℂ] ℂ).analyticAt w
  have hw0_inv : AnalyticAt ℂ (fun w' : ComplexSpace 2 => (w' 0)⁻¹) w :=
    hw0.inv hx1
  have hw1_div_w0 : AnalyticAt ℂ (fun w' : ComplexSpace 2 => w' 1 / w' 0) w :=
    hw1.div hw0 hx1
  have hz_div_w0 : AnalyticAt ℂ (fun w' : ComplexSpace 2 => circlePt radius t / w' 0) w :=
    analyticAt_const.div hw0 hx1
  have houtside : AnalyticAt ℂ (fun w' => mixedOutsideCluster cost c₀ ν (circlePt radius t / w' 0) (w' 1 / w' 0)) w := by
    unfold mixedOutsideCluster
    refine Finset.analyticAt_fun_prod _ fun j hj => ?_
    have hterm : AnalyticAt ℂ (fun w' => circlePt radius t / w' 0 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (w' 1 / w' 0)) w :=
      (hz_div_w0.add analyticAt_const).add (analyticAt_const.mul hw1_div_w0)
    have hne : circlePt radius t / w 0 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (w 1 / w 0) ≠ 0 :=
      outsideFactor_ne_zero hx t hj
    exact hterm.inv hne
  have hden : AnalyticAt ℂ (fun w' => ∏ j ∈ mixedCollisionCluster cost c₀ ν, (circlePt radius t + ((cost j).2 : ℂ) * w' 1)) w := by
    refine Finset.analyticAt_fun_prod _ fun j hj => ?_
    exact analyticAt_const.add (analyticAt_const.mul hw1)
  have hden_ne : (∏ j ∈ mixedCollisionCluster cost c₀ ν, (circlePt radius t + ((cost j).2 : ℂ) * w 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact clusterFactor_ne_zero hx t hj
  have hnum : AnalyticAt ℂ (fun w' => Complex.exp (circlePt radius t) * mixedOutsideCluster cost c₀ ν (circlePt radius t / w' 0) (w' 1 / w' 0)) w :=
    analyticAt_const.mul houtside
  have hquot : AnalyticAt ℂ (fun w' => Complex.exp (circlePt radius t) * mixedOutsideCluster cost c₀ ν (circlePt radius t / w' 0) (w' 1 / w' 0) /
      ∏ j ∈ mixedCollisionCluster cost c₀ ν, (circlePt radius t + ((cost j).2 : ℂ) * w' 1)) w :=
    hnum.div hden hden_ne
  exact analyticAt_const.mul hquot

private lemma clusterIntegrand_continuous {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ) :
    ContinuousOn (fun p : ℝ × ComplexSpace 2 => clusterIntegrand cost c₀ ν radius p.1 p.2)
      (Icc 0 1 ×ˢ (fromCS ⁻¹' (mixedClusterDomain cost c₀ ν radius))) := by
  set S := Icc (0 : ℝ) 1 ×ˢ (fromCS ⁻¹' (mixedClusterDomain cost c₀ ν radius))
  have hZ : Continuous (fun p : ℝ × ComplexSpace 2 => circlePt radius p.1) :=
    (continuous_circlePt radius).comp continuous_fst
  have hp0 : Continuous (fun p : ℝ × ComplexSpace 2 => p.2 0) :=
    (ContinuousLinearMap.proj (0 : Fin 2) : ComplexSpace 2 →L[ℂ] ℂ).continuous.comp continuous_snd
  have hp1 : Continuous (fun p : ℝ × ComplexSpace 2 => p.2 1) :=
    (ContinuousLinearMap.proj (1 : Fin 2) : ComplexSpace 2 →L[ℂ] ℂ).continuous.comp continuous_snd
  have hp0_ne : ∀ p ∈ S, p.2 0 ≠ 0 := fun p hp => hp.2.1
  have hZ_div_p0 : ContinuousOn (fun p => circlePt radius p.1 / p.2 0) S :=
    hZ.continuousOn.div hp0.continuousOn hp0_ne
  have hp1_div_p0 : ContinuousOn (fun p => p.2 1 / p.2 0) S :=
    hp1.continuousOn.div hp0.continuousOn hp0_ne
  have houtside : ContinuousOn (fun p => mixedOutsideCluster cost c₀ ν (circlePt radius p.1 / p.2 0) (p.2 1 / p.2 0)) S := by
    unfold mixedOutsideCluster
    refine continuousOn_finsetProd _ fun j hj => ?_
    have hterm : ContinuousOn (fun p => circlePt radius p.1 / p.2 0 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (p.2 1 / p.2 0)) S :=
      (hZ_div_p0.add continuousOn_const).add (continuousOn_const.mul hp1_div_p0)
    have hne : ∀ p ∈ S, circlePt radius p.1 / p.2 0 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (p.2 1 / p.2 0) ≠ 0 :=
      fun p hp => outsideFactor_ne_zero hp.2 p.1 hj
    exact hterm.inv₀ hne
  have hden : ContinuousOn (fun p => ∏ j ∈ mixedCollisionCluster cost c₀ ν, (circlePt radius p.1 + ((cost j).2 : ℂ) * p.2 1)) S := by
    refine continuousOn_finsetProd _ fun j hj => ?_
    exact hZ.continuousOn.add (continuousOn_const.mul hp1.continuousOn)
  have hden_ne : ∀ p ∈ S, (∏ j ∈ mixedCollisionCluster cost c₀ ν, (circlePt radius p.1 + ((cost j).2 : ℂ) * p.2 1)) ≠ 0 := by
    intro p hp
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact clusterFactor_ne_zero hp.2 p.1 hj
  have hnum : ContinuousOn (fun p => Complex.exp (circlePt radius p.1) * mixedOutsideCluster cost c₀ ν (circlePt radius p.1 / p.2 0) (p.2 1 / p.2 0)) S :=
    ((Complex.continuous_exp.comp (continuous_circlePt radius)).comp continuous_fst).continuousOn.mul houtside
  have hquot : ContinuousOn (fun p => Complex.exp (circlePt radius p.1) * mixedOutsideCluster cost c₀ ν (circlePt radius p.1 / p.2 0) (p.2 1 / p.2 0) /
      ∏ j ∈ mixedCollisionCluster cost c₀ ν, (circlePt radius p.1 + ((cost j).2 : ℂ) * p.2 1)) S :=
    hnum.div hden hden_ne
  exact hZ.continuousOn.mul hquot

private lemma clusterIntegrand_paramAnalytic {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ) :
    ParamAnalytic (fromCS ⁻¹' (mixedClusterDomain cost c₀ ν radius))
      (clusterIntegrand cost c₀ ν radius) 0 1 :=
  ⟨clusterIntegrand_analytic cost c₀ ν radius, clusterIntegrand_continuous cost c₀ ν radius⟩

/- Proof sketch. `mixedClusterDomain` is open: `x.1 ≠ 0` and finitely many
strict norm inequalities, each continuous in `x`. At a point of the domain,
for `z` on the circle of radius `radius` every cluster factor `z + B_j * x.2`
is nonzero (`‖B_j x.2‖ < radius = ‖z‖`) and every outside factor
`z / x.1 + (ν_j - ν) + B_j x.2 / x.1 = (z + (ν_j - ν) x.1 + B_j x.2) / x.1` is
nonzero (`radius < ‖(ν_j - ν) x.1 + B_j x.2‖`). Transport `ℂ × ℂ` to
`ComplexSpace 2`, check `ParamAnalytic` of the integrand on the open domain
(continuous on `[0,1] ×ˢ U`, analytic in `x` for each `t`), apply
`ParamAnalytic.analyticOnNhd_integral`, and multiply by the entire prefactor
`exp (-ν x.1) * x.1 ^ (card - 1)`. -/
private lemma mixedClusterContribution_eq_prod (r : ℕ) (cost : MixedCostList r)
    (c₀ ν radius : ℝ) :
    mixedClusterContribution cost c₀ ν radius =
      (fun x : ℂ × ℂ => Complex.exp (-(ν : ℂ) * x.1) * x.1 ^ ((mixedCollisionCluster cost c₀ ν).card - 1)) *
        ((fun w => ∫ t in (0 : ℝ)..1, clusterIntegrand cost c₀ ν radius t w) ∘ toCS) := by
  ext x
  dsimp [mixedClusterContribution]
  rfl

/-- The whole-cluster contour contribution is analytic on its cluster domain.
Source: `08-mixed.tex:453–479`. -/
theorem mixedClusterContribution_analytic (r : ℕ) (cost : MixedCostList r)
    (c₀ ν radius : ℝ) :
    AnalyticOnNhd ℂ (mixedClusterContribution cost c₀ ν radius)
      (mixedClusterDomain cost c₀ ν radius) := by
  rw [mixedClusterContribution_eq_prod]
  let U := fromCS ⁻¹' (mixedClusterDomain cost c₀ ν radius)
  have hU : IsOpen U := (isOpen_mixedClusterDomain cost c₀ ν radius).preimage fromCS.continuous
  have hPA : ParamAnalytic U (clusterIntegrand cost c₀ ν radius) 0 1 :=
    clusterIntegrand_paramAnalytic cost c₀ ν radius
  have hInt : AnalyticOnNhd ℂ (fun w => ∫ t in (0 : ℝ)..1, clusterIntegrand cost c₀ ν radius t w) U :=
    ParamAnalytic.analyticOnNhd_integral hPA hU zero_le_one
  have hInt_comp : AnalyticOnNhd ℂ ((fun w => ∫ t in (0 : ℝ)..1, clusterIntegrand cost c₀ ν radius t w) ∘ toCS)
      (toCS ⁻¹' U) := fun x hx =>
    (hInt (toCS x) hx).compContinuousLinearMap
  rw [preimage_toCS_U] at hInt_comp
  have hpref : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => Complex.exp (-(ν : ℂ) * x.1) *
      x.1 ^ ((mixedCollisionCluster cost c₀ ν).card - 1)) (mixedClusterDomain cost c₀ ν radius) :=
    (prefactor_analytic ν _).mono (subset_univ _)
  exact hpref.mul hInt_comp

end Hilbert16.MixedLayers
