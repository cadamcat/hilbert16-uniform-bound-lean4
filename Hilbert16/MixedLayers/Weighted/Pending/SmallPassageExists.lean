import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

section SmallPassageHelpers

open MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

/-! ### Section 1: Entirety and additive splitting of `exponentialConvolution` -/

private theorem analyticOnNhd_integral_Icc_entire_finite {d : ℕ}
    {H : (Fin d → ℂ) × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) :
    AnalyticOnNhd ℂ (fun y : Fin d → ℂ => ∫ s in (0 : ℝ)..1, H (y, (s : ℂ))) Set.univ := by
  refine Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticOnNhd_of_differentiableOn_finite
    isOpen_univ fun y₀ _ => ?_
  let L_inl : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ := ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ
  have hinl_norm : ‖L_inl‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [L_inl, Prod.norm_def]
  let ψ : ℝ × (Fin d → ℂ) → (Fin d → ℂ) × ℂ := fun p => (p.2, (p.1 : ℂ))
  have hψ_cont : Continuous ψ :=
    continuous_snd.prodMk (Complex.continuous_ofReal.comp continuous_fst)
  let T_tube : Set ((Fin d → ℂ) × ℂ) :=
    ψ '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ 1)
  have hTc : IsCompact T_tube :=
    (isCompact_Icc.prod (isCompact_closedBall y₀ 1)).image hψ_cont
  have hfd : ContinuousOn (fderiv ℂ H) Set.univ :=
    (hH.fderiv_of_isOpen isOpen_univ).continuousOn
  obtain ⟨M_raw, hM_raw⟩ :=
    (hTc.image_of_continuousOn (hfd.mono (Set.subset_univ _))).isBounded.exists_norm_le
  let M_bd : ℝ := max M_raw 0
  have hIoc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Set.Ioc_subset_Icc_self
  have hH_cont : Continuous H := continuousOn_univ.mp hH.continuousOn
  have hF_cont : ∀ y : Fin d → ℂ, ContinuousOn (fun s : ℝ => H (y, (s : ℂ)))
      (Set.Icc (0 : ℝ) 1) := by
    intro y
    exact (hH_cont.comp (continuous_const.prodMk Complex.continuous_ofReal)).continuousOn
  let F'_map (y : Fin d → ℂ) (s : ℝ) : (Fin d → ℂ) →L[ℂ] ℂ :=
    (fderiv ℂ H (y, (s : ℂ))).comp L_inl
  have hF'0_cont : ContinuousOn (F'_map y₀) (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s : ℝ => fderiv ℂ H (y₀, (s : ℂ))) (Set.Icc (0 : ℝ) 1) :=
      hfd.comp (continuous_const.prodMk Complex.continuous_ofReal).continuousOn
        (fun s _ => Set.mem_univ _)
    exact h1.clm_comp continuousOn_const
  have hhas : HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, H (y, (s : ℂ)))
      (∫ s in (0 : ℝ)..1, F'_map y₀ s) y₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y s => H (y, (s : ℂ)))
      (F' := F'_map)
      (s := Metric.ball y₀ 1)
      (bound := fun _ : ℝ => M_bd)
      (Metric.ball_mem_nhds y₀ zero_lt_one) ?_
      ((hF_cont y₀).intervalIntegrable_of_Icc zero_le_one) ?_ ?_
      intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun y =>
        (hF_cont y).aestronglyMeasurable_of_subset_isCompact
          isCompact_Icc measurableSet_uIoc hIoc
    · exact hF'0_cont.aestronglyMeasurable_of_subset_isCompact
        isCompact_Icc measurableSet_uIoc hIoc
    · refine Filter.Eventually.of_forall fun s hs y hy => ?_
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := hIoc hs
      have hy_T : (y, (s : ℂ)) ∈ T_tube :=
        ⟨(s, y), ⟨hs_Icc, Metric.ball_subset_closedBall hy⟩, rfl⟩
      have hfd_le : ‖fderiv ℂ H (y, (s : ℂ))‖ ≤ M_bd :=
        (hM_raw _ ⟨_, hy_T, rfl⟩).trans (le_max_left _ _)
      calc
        ‖F'_map y s‖ ≤ ‖fderiv ℂ H (y, (s : ℂ))‖ * ‖L_inl‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M_bd * 1 := mul_le_mul hfd_le hinl_norm (norm_nonneg _) (le_max_right _ _)
        _ = M_bd := mul_one _
    · refine Filter.Eventually.of_forall fun s _ y _ => ?_
      have hH_diff : HasFDerivAt H (fderiv ℂ H (y, (s : ℂ))) (y, (s : ℂ)) :=
        (hH _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have hinl_diff : HasFDerivAt (fun y' : Fin d → ℂ => (y', (s : ℂ))) L_inl y := by
        simpa [L_inl] using (L_inl.hasFDerivAt (x := y)).add_const ((0 : Fin d → ℂ), (s : ℂ))
      simpa [Function.comp_def, F'_map] using hH_diff.comp y hinl_diff
  exact hhas.differentiableAt.differentiableWithinAt

private theorem analyticOnNhd_integral_Icc_entire_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {H : E × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) :
    AnalyticOnNhd ℂ (fun q : E => ∫ s in (0 : ℝ)..1, H (q, (s : ℂ))) Set.univ := by
  let d : ℕ := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ E).equivFunL
  let H' : (Fin d → ℂ) × ℂ → ℂ := fun p => H (e.symm p.1, p.2)
  have hH' : AnalyticOnNhd ℂ H' Set.univ := by
    have hmap : AnalyticOnNhd ℂ (fun p : (Fin d → ℂ) × ℂ => (e.symm p.1, p.2)) Set.univ :=
      (e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ)).analyticOnNhd _ |>.prod
        ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) ℂ).analyticOnNhd _)
    exact hH.comp hmap (fun _ _ => Set.mem_univ _)
  have hInt' := analyticOnNhd_integral_Icc_entire_finite hH'
  intro q _
  have hcomp := (hInt' (e q) (Set.mem_univ _)).comp (e.toContinuousLinearMap.analyticAt q)
  have heq : (fun x : E => ∫ s in (0 : ℝ)..1, H' (e x, (s : ℂ))) =
      fun x : E => ∫ s in (0 : ℝ)..1, H (x, (s : ℂ)) := by
    funext x
    simp [H']
  change AnalyticAt ℂ (fun x : E => ∫ s in (0 : ℝ)..1, H' (e x, (s : ℂ))) q at hcomp
  simpa [heq] using hcomp

private theorem ofFn_succ_succ {α : Type*} {r : ℕ} (c : Fin (r + 2) → α) :
    List.ofFn c = c 0 :: c 1 :: List.ofFn (fun i : Fin r => c i.succ.succ) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  rfl

private theorem ofFn_tail_succ {α : Type*} {r : ℕ} (c : Fin (r + 2) → α) :
    c 1 :: List.ofFn (fun i : Fin r => c i.succ.succ) = List.ofFn (Fin.tail c) := by
  rw [List.ofFn_succ]
  rfl

private theorem exponentialConvolution_ofFn_succ {r : ℕ} (c : Fin (r + 2) → ℂ) (L : ℂ) :
    exponentialConvolution (List.ofFn c) L =
      L * ∫ t in (0 : ℝ)..1,
        Complex.exp (-c 0 * (L * (t : ℂ))) *
          exponentialConvolution (List.ofFn (Fin.tail c)) (L * (1 - (t : ℂ))) := by
  rw [ofFn_succ_succ]
  simp only [exponentialConvolution, ofFn_tail_succ]

private theorem analyticOnNhd_exponentialConvolution_ofFn :
    ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn p.1) p.2) Set.univ
  | 0 => by
      have heq : (fun p : (Fin 1 → ℂ) × ℂ => exponentialConvolution (List.ofFn p.1) p.2) =
          fun p => Complex.exp (-p.1 0 * p.2) := by
        funext p
        rw [List.ofFn_succ, List.ofFn_zero]
        rfl
      rw [heq]
      let π0 : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℂ _ _)
      let πL : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ _ _
      exact ((π0.analyticOnNhd Set.univ).neg.mul (πL.analyticOnNhd Set.univ)).cexp
  | r + 1 => by
      have ih := analyticOnNhd_exponentialConvolution_ofFn r
      let E := (Fin (r + 2) → ℂ) × ℂ
      let πc0 : (E × ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (0 : Fin (r + 2))).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ E ℂ))
      let πL_prod : (E × ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.fst ℂ E ℂ)
      let πt : (E × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ E ℂ
      let tailCLM : (Fin (r + 2) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
      let πtail : (E × ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
        tailCLM.comp ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ E ℂ))
      have harg : AnalyticOnNhd ℂ
          (fun q : E × ℂ => (πtail q, πL_prod q * (1 - πt q))) Set.univ :=
        (πtail.analyticOnNhd Set.univ).prod
          ((πL_prod.analyticOnNhd Set.univ).mul
            (analyticOnNhd_const.sub (πt.analyticOnNhd Set.univ)))
      have hH : AnalyticOnNhd ℂ
          (fun q : E × ℂ =>
            Complex.exp (-q.1.1 0 * (q.1.2 * q.2)) *
              exponentialConvolution (List.ofFn (Fin.tail q.1.1)) (q.1.2 * (1 - q.2)))
          Set.univ := by
        have hexp : AnalyticOnNhd ℂ (fun q : E × ℂ => Complex.exp (-πc0 q * (πL_prod q * πt q)))
            Set.univ :=
          ((πc0.analyticOnNhd Set.univ).neg.mul
            ((πL_prod.analyticOnNhd Set.univ).mul (πt.analyticOnNhd Set.univ))).cexp
        have hconv : AnalyticOnNhd ℂ
            (fun q : E × ℂ => exponentialConvolution (List.ofFn (πtail q))
              (πL_prod q * (1 - πt q))) Set.univ :=
          ih.comp harg (fun _ _ => Set.mem_univ _)
        exact hexp.mul hconv
      have hint := analyticOnNhd_integral_Icc_entire_finDim hH
      let πL : E →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ _ _
      have hprod := (πL.analyticOnNhd Set.univ).mul hint
      refine AnalyticOnNhd.congr isOpen_univ hprod fun p _ => ?_
      exact (exponentialConvolution_ofFn_succ p.1 p.2).symm

private theorem analyticOnNhd_exponentialConvolution_const {r : ℕ} (c : Fin (r + 1) → ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => exponentialConvolution (List.ofFn c) z) Set.univ := by
  have h1 := analyticOnNhd_exponentialConvolution_ofFn r
  have hpair : AnalyticOnNhd ℂ (fun z : ℂ => (c, z)) Set.univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  exact h1.comp hpair (fun _ _ => Set.mem_univ _)

private theorem hasDerivAt_mul_integral_scale {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    (Z : ℂ) :
    HasDerivAt (fun w : ℂ => w * ∫ u in (0 : ℝ)..1, F (w * (u : ℂ))) (F Z) Z := by
  have hF_diff : Differentiable ℂ F := fun z => (hF z (Set.mem_univ z)).differentiableAt
  have hF_cont : Continuous F := hF_diff.continuous
  have hF'_diff : Differentiable ℂ (deriv F) := fun z =>
    ((hF.deriv_of_isOpen isOpen_univ) z (Set.mem_univ z)).differentiableAt
  have hF'_cont : Continuous (deriv F) := hF'_diff.continuous
  have h_cont_w : ∀ w : ℂ, Continuous (fun u : ℝ => F (w * (u : ℂ))) :=
    fun _ => hF_cont.comp (continuous_const.mul Complex.continuous_ofReal)
  have h_cont_deriv : ∀ w : ℂ, Continuous (fun u : ℝ => deriv F (w * (u : ℂ)) * (u : ℂ)) :=
    fun _ => (hF'_cont.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      Complex.continuous_ofReal
  let R_ball : ℝ := ‖Z‖ + 1
  obtain ⟨M_raw, hM_raw⟩ :=
    ((isCompact_closedBall (0 : ℂ) R_ball).image hF'_cont).isBounded.exists_norm_le
  let M_bd : ℝ := max M_raw 0
  have hIoc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Set.Ioc_subset_Icc_self
  have h_int_deriv : HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, F (w * (u : ℂ)))
      (∫ u in (0 : ℝ)..1, deriv F (Z * (u : ℂ)) * (u : ℂ)) Z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume)
      (F := fun w u => F (w * (u : ℂ)))
      (F' := fun w u => deriv F (w * (u : ℂ)) * (u : ℂ))
      (s := Metric.ball Z 1)
      (bound := fun _ : ℝ => M_bd)
      (Metric.ball_mem_nhds Z zero_lt_one) ?_
      ((h_cont_w Z).intervalIntegrable 0 1)
      ?_ ?_ intervalIntegrable_const ?_).2
    · exact Filter.Eventually.of_forall fun w => (h_cont_w w).aestronglyMeasurable
    · exact (h_cont_deriv Z).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u hu w hw => ?_
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := hIoc hu
      have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_Icc.1]
        exact hu_Icc.2
      have hw_norm : ‖w‖ ≤ R_ball := by
        have hw_lt : ‖w - Z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have htri := norm_add_le (w - Z) Z
        rw [sub_add_cancel] at htri
        linarith
      have hwu_mem : w * (u : ℂ) ∈ Metric.closedBall (0 : ℂ) R_ball := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
        calc
          ‖w‖ * ‖(u : ℂ)‖ ≤ R_ball * 1 := mul_le_mul hw_norm hu_norm (norm_nonneg _) (by positivity)
          _ = R_ball := mul_one _
      have hfd_le : ‖deriv F (w * (u : ℂ))‖ ≤ M_bd :=
        (hM_raw _ ⟨_, hwu_mem, rfl⟩).trans (le_max_left _ _)
      rw [norm_mul]
      calc
        ‖deriv F (w * (u : ℂ))‖ * ‖(u : ℂ)‖ ≤ M_bd * 1 :=
          mul_le_mul hfd_le hu_norm (norm_nonneg _) (le_max_right _ _)
        _ = M_bd := mul_one _
    · refine Filter.Eventually.of_forall fun u _ w _ => ?_
      have hw_der : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (u : ℂ)
      have hF_der := (hF_diff (w * (u : ℂ))).hasDerivAt
      exact hF_der.comp w hw_der
  have h_ftc : (1 : ℂ) * (∫ u in (0 : ℝ)..1, F (Z * (u : ℂ))) +
      Z * (∫ u in (0 : ℝ)..1, deriv F (Z * (u : ℂ)) * (u : ℂ)) = F Z := by
    have h_cont_Zderiv : Continuous (fun u : ℝ => Z * (deriv F (Z * (u : ℂ)) * (u : ℂ))) :=
      continuous_const.mul (h_cont_deriv Z)
    rw [one_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((h_cont_w Z).intervalIntegrable 0 1)
      (h_cont_Zderiv.intervalIntegrable 0 1)]
    have h_prim : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (u : ℂ) * F (Z * (u : ℂ)))
          (F (Z * (u : ℂ)) + Z * (deriv F (Z * (u : ℂ)) * (u : ℂ))) u := by
      intro u _
      have hu_der : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u :=
        Complex.ofRealCLM.hasDerivAt (x := u)
      have hZu_der : HasDerivAt (fun u : ℝ => Z * (u : ℂ)) (Z * 1) u :=
        hu_der.const_mul Z
      have hFZu_der : HasDerivAt (fun u : ℝ => F (Z * (u : ℂ)))
          (deriv F (Z * (u : ℂ)) * (Z * 1)) u :=
        (hF_diff (Z * (u : ℂ))).hasDerivAt.comp u hZu_der
      convert hu_der.mul hFZu_der using 1
      ring
    have h_int_sum : IntervalIntegrable
        (fun u : ℝ => F (Z * (u : ℂ)) + Z * (deriv F (Z * (u : ℂ)) * (u : ℂ)))
        MeasureTheory.volume 0 1 :=
      ((h_cont_w Z).add h_cont_Zderiv).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim h_int_sum]
    simp
  rw [← h_ftc]
  exact (hasDerivAt_id Z).mul h_int_deriv

private theorem hasDerivAt_exp_mul_exponentialConvolution (r : ℕ) (c : Fin (r + 2) → ℂ) (Z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (c 0 * w) * exponentialConvolution (List.ofFn c) w)
      (Complex.exp (c 0 * Z) * exponentialConvolution (List.ofFn (Fin.tail c)) Z) Z := by
  let F : ℂ → ℂ := fun z =>
    Complex.exp (c 0 * z) * exponentialConvolution (List.ofFn (Fin.tail c)) z
  have hF : AnalyticOnNhd ℂ F Set.univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).cexp.mul
      (analyticOnNhd_exponentialConvolution_const (Fin.tail c))
  have h_eq : (fun w : ℂ => Complex.exp (c 0 * w) * exponentialConvolution (List.ofFn c) w) =
      fun w : ℂ => w * ∫ u in (0 : ℝ)..1, F (w * (u : ℂ)) := by
    funext w
    rw [exponentialConvolution_ofFn_succ]
    have h_mul : Complex.exp (c 0 * w) *
        (w * ∫ t in (0 : ℝ)..1,
          Complex.exp (-c 0 * (w * (t : ℂ))) *
            exponentialConvolution (List.ofFn (Fin.tail c)) (w * (1 - (t : ℂ)))) =
        w * ∫ t in (0 : ℝ)..1, F (w * ((1 - t : ℝ) : ℂ)) := by
      rw [← mul_assoc, mul_comm (Complex.exp (c 0 * w)) w, mul_assoc,
        ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [F]
      rw [← mul_assoc, ← Complex.exp_add]
      push_cast
      congr 2
      ring
    rw [h_mul]
    congr 1
    simpa [sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => F (w * (u : ℂ))) (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 : ℝ))
  rw [h_eq]
  exact hasDerivAt_mul_integral_scale hF Z

private def takeFin {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1)) : Fin (k.val + 1) → ℂ :=
  fun i => c ⟨i.val, by omega⟩

private def dropFin {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1)) : Fin (r - k.val + 1) → ℂ :=
  fun i => c ⟨k.val + i.val, by omega⟩

private def takeList {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1)) : List ℂ :=
  List.ofFn (takeFin c k)

private def dropList {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1)) : List ℂ :=
  List.ofFn (dropFin c k)

private theorem length_takeList {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1)) :
    (takeList c k).length = k.val + 1 :=
  List.length_ofFn

private theorem length_dropList {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1)) :
    (dropList c k).length = r - k.val + 1 :=
  List.length_ofFn

private theorem getElem_takeList {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1))
    (i : ℕ) (hi : i < (takeList c k).length) :
    (takeList c k)[i] = c ⟨i, by rw [length_takeList] at hi; omega⟩ :=
  List.getElem_ofFn hi

private theorem getElem_dropList {r : ℕ} (c : Fin (r + 1) → ℂ) (k : Fin (r + 1))
    (i : ℕ) (hi : i < (dropList c k).length) :
    (dropList c k)[i] = c ⟨k.val + i, by rw [length_dropList] at hi; omega⟩ :=
  List.getElem_ofFn hi

private theorem takeList_zero {r : ℕ} (c : Fin (r + 1) → ℂ) :
    takeList c 0 = [c 0] := by
  refine List.ext_getElem (by rw [length_takeList]; rfl) fun i h1 h2 => ?_
  have hi : i = 0 := by simp at h2; omega
  subst hi
  rw [getElem_takeList]
  simp

private theorem dropList_zero {r : ℕ} (c : Fin (r + 1) → ℂ) :
    dropList c 0 = List.ofFn c := by
  refine List.ext_getElem (by rw [length_dropList, List.length_ofFn]; simp) fun i h1 h2 => ?_
  rw [getElem_dropList, List.getElem_ofFn]
  congr 1
  ext
  simp

private theorem dropList_succ {r : ℕ} (c : Fin (r + 2) → ℂ) (k' : Fin (r + 1)) :
    dropList c k'.succ = dropList (Fin.tail c) k' := by
  refine List.ext_getElem (by rw [length_dropList, length_dropList]; dsimp; omega) fun i h1 h2 => ?_
  rw [getElem_dropList, getElem_dropList]
  dsimp [Fin.tail]
  congr 1
  ext
  dsimp
  omega

private theorem exponentialConvolution_ofFn_zero_clock {r : ℕ} (c : Fin (r + 1) → ℂ) :
    exponentialConvolution (List.ofFn c) 0 = if r = 0 then 1 else 0 := by
  cases r with
  | zero =>
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [exponentialConvolution]
  | succ r =>
      rw [exponentialConvolution_ofFn_succ]
      simp

private theorem exponentialConvolution_add :
    ∀ (r : ℕ) (c : Fin (r + 1) → ℂ) (L₁ L₂ : ℂ),
      exponentialConvolution (List.ofFn c) (L₁ + L₂) =
        ∑ k : Fin (r + 1),
          exponentialConvolution (List.ofFn (takeFin c k)) L₁ *
            exponentialConvolution (List.ofFn (dropFin c k)) L₂
  | 0, c, L₁, L₂ => by
      rw [Fin.sum_univ_one]
      change exponentialConvolution (List.ofFn c) (L₁ + L₂) =
        exponentialConvolution (takeList c 0) L₁ *
          exponentialConvolution (dropList c 0) L₂
      have hfull : List.ofFn c = [c 0] := by
        rw [List.ofFn_succ, List.ofFn_zero]
      rw [takeList_zero, dropList_zero, hfull]
      simp only [exponentialConvolution, ← Complex.exp_add]
      congr 1
      ring
  | r + 1, c, L₁, L₂ => by
      have ih := exponentialConvolution_add r (Fin.tail c)
      let lhsFn (s : ℝ) : ℂ :=
        Complex.exp (c 0 * ((s : ℂ) * L₁)) *
          exponentialConvolution (List.ofFn c) ((s : ℂ) * L₁ + L₂)
      let rhsTerm (k : Fin (r + 2)) (s : ℝ) : ℂ :=
        Complex.exp (c 0 * ((s : ℂ) * L₁)) *
          exponentialConvolution (takeList c k) ((s : ℂ) * L₁) *
          exponentialConvolution (dropList c k) L₂
      let diffFn (s : ℝ) : ℂ := lhsFn s - ∑ k : Fin (r + 2), rhsTerm k s
      have h_lhs_deriv : ∀ s : ℝ, HasDerivAt lhsFn
          (Complex.exp (c 0 * ((s : ℂ) * L₁)) *
            exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁) s := by
        intro s
        have h_eq : lhsFn = fun s : ℝ =>
            Complex.exp (-c 0 * L₂) *
              (Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂)) *
                exponentialConvolution (List.ofFn c) ((s : ℂ) * L₁ + L₂)) := by
          funext t
          dsimp [lhsFn]
          rw [← mul_assoc (Complex.exp (-c 0 * L₂)), ← Complex.exp_add]
          congr 2
          ring
        rw [h_eq]
        have hs_der : HasDerivAt (fun t : ℝ => (t : ℂ) * L₁ + L₂) L₁ s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const L₁).add_const L₂
        have hcomp := (hasDerivAt_exp_mul_exponentialConvolution r c ((s : ℂ) * L₁ + L₂)).comp s hs_der
        have hmul : HasDerivAt
            (fun s : ℝ =>
              Complex.exp (-c 0 * L₂) *
                (Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂)) *
                  exponentialConvolution (List.ofFn c) ((s : ℂ) * L₁ + L₂)))
            (Complex.exp (-c 0 * L₂) *
              (Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂)) *
                exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁)) s :=
          hcomp.const_mul (Complex.exp (-c 0 * L₂))
        have hd_eq :
            Complex.exp (-c 0 * L₂) *
              (Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂)) *
                exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁) =
            Complex.exp (c 0 * ((s : ℂ) * L₁)) *
              exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁ := by
          have hexp : Complex.exp (-c 0 * L₂) * Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂)) =
              Complex.exp (c 0 * ((s : ℂ) * L₁)) := by
            rw [← Complex.exp_add]
            congr 1
            ring
          calc
            Complex.exp (-c 0 * L₂) *
                (Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂)) *
                  exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁) =
              (Complex.exp (-c 0 * L₂) * Complex.exp (c 0 * ((s : ℂ) * L₁ + L₂))) *
                exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁ := by ring
            _ = _ := by rw [hexp]
        rw [← hd_eq]
        exact hmul
      have h_rhs0_deriv : ∀ s : ℝ, HasDerivAt (rhsTerm 0) 0 s := by
        intro s
        have h_eq : rhsTerm 0 = fun _ : ℝ => exponentialConvolution (List.ofFn c) L₂ := by
          funext t
          dsimp [rhsTerm]
          rw [takeList_zero, dropList_zero]
          simp only [exponentialConvolution, ← Complex.exp_add]
          have h0 : c 0 * ((t : ℂ) * L₁) + -c 0 * ((t : ℂ) * L₁) = 0 := by ring
          rw [h0, Complex.exp_zero, one_mul]
        rw [h_eq]
        exact hasDerivAt_const s _
      have h_rhs_succ_deriv : ∀ (k' : Fin (r + 1)) (s : ℝ),
          HasDerivAt (rhsTerm k'.succ)
            (Complex.exp (c 0 * ((s : ℂ) * L₁)) *
              exponentialConvolution (takeList (Fin.tail c) k') ((s : ℂ) * L₁) * L₁ *
              exponentialConvolution (dropList (Fin.tail c) k') L₂) s := by
        intro k' s
        have hs_der : HasDerivAt (fun t : ℝ => (t : ℂ) * L₁) L₁ s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const L₁
        have htake_zero : takeFin c k'.succ 0 = c 0 := rfl
        have htake_tail : List.ofFn (Fin.tail (takeFin c k'.succ)) = takeList (Fin.tail c) k' := rfl
        have hcomp := (hasDerivAt_exp_mul_exponentialConvolution k'.val
          (takeFin c k'.succ) ((s : ℂ) * L₁)).comp s hs_der
        rw [htake_zero, htake_tail] at hcomp
        dsimp [rhsTerm]
        rw [dropList_succ]
        exact hcomp.mul_const _
      have h_diff_deriv : ∀ s : ℝ, HasDerivAt diffFn 0 s := by
        intro s
        have h_sum_eq : (fun t : ℝ => ∑ k : Fin (r + 2), rhsTerm k t) =
            fun t : ℝ => rhsTerm 0 t + ∑ k' : Fin (r + 1), rhsTerm k'.succ t := by
          funext t
          exact Fin.sum_univ_succ (fun k => rhsTerm k t)
        have h_sum_der : HasDerivAt (fun t : ℝ => ∑ k' : Fin (r + 1), rhsTerm k'.succ t)
            (∑ k' : Fin (r + 1),
              Complex.exp (c 0 * ((s : ℂ) * L₁)) *
                exponentialConvolution (takeList (Fin.tail c) k') ((s : ℂ) * L₁) * L₁ *
                exponentialConvolution (dropList (Fin.tail c) k') L₂) s := by
          simpa using HasDerivAt.fun_sum fun k' _ => h_rhs_succ_deriv k' s
        have h_rhs_der : HasDerivAt (fun t : ℝ => ∑ k : Fin (r + 2), rhsTerm k t)
            (Complex.exp (c 0 * ((s : ℂ) * L₁)) *
              exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁) s := by
          rw [h_sum_eq]
          have h_match :
              0 + ∑ k' : Fin (r + 1),
                Complex.exp (c 0 * ((s : ℂ) * L₁)) *
                  exponentialConvolution (takeList (Fin.tail c) k') ((s : ℂ) * L₁) * L₁ *
                  exponentialConvolution (dropList (Fin.tail c) k') L₂ =
              Complex.exp (c 0 * ((s : ℂ) * L₁)) *
                exponentialConvolution (List.ofFn (Fin.tail c)) ((s : ℂ) * L₁ + L₂) * L₁ := by
            rw [zero_add, ih ((s : ℂ) * L₁) L₂, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k' _ => ?_
            dsimp [takeList, dropList]
            ring
          rw [← h_match]
          exact (h_rhs0_deriv s).add h_sum_der
        have h_sub := (h_lhs_deriv s).sub h_rhs_der
        rwa [sub_self] at h_sub
      have h_diff_zero : diffFn 0 = 0 := by
        dsimp [diffFn, lhsFn, rhsTerm]
        rw [Fin.sum_univ_succ]
        simp only [zero_mul, mul_zero, Complex.exp_zero, one_mul, zero_add]
        rw [takeList_zero, dropList_zero]
        simp only [exponentialConvolution, mul_zero, Complex.exp_zero, one_mul]
        have h_rest : (∑ x : Fin (r + 1),
            exponentialConvolution (takeList c x.succ) 0 *
              exponentialConvolution (dropList c x.succ) L₂) = 0 := by
          refine Finset.sum_eq_zero fun k' _ => ?_
          dsimp [takeList]
          rw [exponentialConvolution_ofFn_zero_clock (takeFin c k'.succ)]
          simp
        rw [h_rest, add_zero, sub_self]
      have h_diff_one : diffFn 1 = 0 := by
        have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := (1 : ℝ))
          (fun s _ => h_diff_deriv s) (intervalIntegrable_const (c := (0 : ℂ)))
        rw [intervalIntegral.integral_zero, h_diff_zero, sub_zero] at h_int
        exact h_int.symm
      have h_eq1 : lhsFn 1 = ∑ k : Fin (r + 2), rhsTerm k 1 := sub_eq_zero.mp h_diff_one
      dsimp [lhsFn, rhsTerm, takeList, dropList] at h_eq1
      simp only [one_mul] at h_eq1
      have h_exp_ne : Complex.exp (c 0 * L₁) ≠ 0 := Complex.exp_ne_zero _
      apply mul_left_cancel₀ h_exp_ne
      rw [h_eq1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

/-! ### Section 2: Simplex bounds on the three polygon segments -/

private theorem exp_neg_rate_le_add {a' α₀ β₀ t S₀ : ℝ}
    (hα : 0 ≤ α₀) (hβ : 0 ≤ β₀) (hfast : a' ≤ α₀ ∨ a' ≤ β₀)
    (ht : 0 ≤ t) (hS₀ : 0 ≤ S₀) :
    Real.exp (-(α₀ * t + β₀ * S₀)) ≤ Real.exp (-a' * t) + Real.exp (-a' * S₀) := by
  rcases hfast with hα_fast | hβ_fast
  · have h1 : a' * t ≤ α₀ * t + β₀ * S₀ :=
      (mul_le_mul_of_nonneg_right hα_fast ht).trans (le_add_of_nonneg_right (mul_nonneg hβ hS₀))
    have h2 : Real.exp (-(α₀ * t + β₀ * S₀)) ≤ Real.exp (-a' * t) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h2.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  · have h1 : a' * S₀ ≤ α₀ * t + β₀ * S₀ :=
      (mul_le_mul_of_nonneg_right hβ_fast hS₀).trans (le_add_of_nonneg_left (mul_nonneg hα ht))
    have h2 : Real.exp (-(α₀ * t + β₀ * S₀)) ≤ Real.exp (-a' * S₀) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h2.trans (le_add_of_nonneg_left (Real.exp_nonneg _))

private def seg1Phi (a' S₀ t₀ : ℝ) : ℝ :=
  (Real.exp (-a' * t₀) - Real.exp (-a' * S₀)) / a' + (S₀ - t₀) * Real.exp (-a' * S₀)

private theorem seg1Phi_self (a' S₀ : ℝ) : seg1Phi a' S₀ S₀ = 0 := by
  simp [seg1Phi]

private theorem seg1Phi_nonneg {a' S₀ t₀ : ℝ} (ha' : 0 < a') (ht₀ : t₀ ≤ S₀) :
    0 ≤ seg1Phi a' S₀ t₀ := by
  unfold seg1Phi
  have h1 : -a' * S₀ ≤ -a' * t₀ := by nlinarith
  have h2 : 0 ≤ Real.exp (-a' * t₀) - Real.exp (-a' * S₀) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr h1)
  have h3 : 0 ≤ S₀ - t₀ := sub_nonneg.mpr ht₀
  positivity

private theorem seg1Phi_zero_le {a' S₀ : ℝ} (ha' : 0 < a') :
    seg1Phi a' S₀ 0 ≤ 1 / a' + S₀ * Real.exp (-a' * S₀) := by
  unfold seg1Phi
  simp only [mul_zero, Real.exp_zero, sub_zero]
  have h1 : 1 - Real.exp (-a' * S₀) ≤ 1 := sub_le_self 1 (Real.exp_nonneg _)
  have h2 : (1 - Real.exp (-a' * S₀)) / a' ≤ 1 / a' :=
    div_le_div_of_nonneg_right h1 ha'.le
  linarith

private theorem hasDerivAt_seg1Phi {a' S₀ : ℝ} (ha' : 0 < a') (t₀ : ℝ) :
    HasDerivAt (seg1Phi a' S₀) (-(Real.exp (-a' * t₀) + Real.exp (-a' * S₀))) t₀ := by
  unfold seg1Phi
  have h1 : HasDerivAt (fun x : ℝ => -a' * x) (-a') t₀ := by
    simpa using (hasDerivAt_id t₀).const_mul (-a')
  have h2 : HasDerivAt (fun x : ℝ => (Real.exp (-a' * x) - Real.exp (-a' * S₀)) / a')
      ((Real.exp (-a' * t₀) * (-a')) / a') t₀ :=
    ((h1.exp).sub_const (Real.exp (-a' * S₀))).div_const a'
  have h3 : HasDerivAt (fun x : ℝ => (S₀ - x) * Real.exp (-a' * S₀))
      ((0 - 1) * Real.exp (-a' * S₀)) t₀ :=
    ((hasDerivAt_const t₀ S₀).sub (hasDerivAt_id t₀)).mul_const (Real.exp (-a' * S₀))
  convert h2.add h3 using 1
  have ha'_ne : a' ≠ 0 := ha'.ne'
  field_simp [ha'_ne]
  ring

private theorem integral_seg1Phi_step {a' S₀ t₀ : ℝ} (ha' : 0 < a') (m : ℕ) :
    ∫ t in (0 : ℝ)..1,
      (S₀ - t₀) * (Real.exp (-a' * (t₀ + (S₀ - t₀) * t)) + Real.exp (-a' * S₀)) *
        (seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t)) ^ m / (m.factorial : ℝ) =
      (seg1Phi a' S₀ t₀) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let g (t : ℝ) : ℝ :=
    -(seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t)) ^ (m + 1) / ((m + 1).factorial : ℝ)
  let g' (t : ℝ) : ℝ :=
    (S₀ - t₀) * (Real.exp (-a' * (t₀ + (S₀ - t₀) * t)) + Real.exp (-a' * S₀)) *
      (seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t)) ^ m / (m.factorial : ℝ)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have ht_lin : HasDerivAt (fun s : ℝ => t₀ + (S₀ - t₀) * s) (S₀ - t₀) t := by
      simpa using ((hasDerivAt_id t).const_mul (S₀ - t₀)).const_add t₀
    have hphi := (hasDerivAt_seg1Phi (S₀ := S₀) ha' (t₀ + (S₀ - t₀) * t)).comp t ht_lin
    have hpow : HasDerivAt g
        (-(((m + 1 : ℕ) : ℝ) * (seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t)) ^ (m + 1 - 1) *
          (-(Real.exp (-a' * (t₀ + (S₀ - t₀) * t)) + Real.exp (-a' * S₀)) * (S₀ - t₀))) /
          ((m + 1).factorial : ℝ)) t :=
      ((hphi.pow (m + 1)).neg).div_const ((m + 1).factorial : ℝ)
    convert hpow using 1
    dsimp [g']
    rw [Nat.factorial_succ]
    push_cast
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1_ne, hfac_ne]
  have hg'_cont : Continuous g' := by
    dsimp [g', seg1Phi]
    continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 1)]
  dsimp [g]
  have h1 : t₀ + (S₀ - t₀) * 1 = S₀ := by ring
  have h0 : t₀ + (S₀ - t₀) * 0 = t₀ := by ring
  rw [h1, h0, seg1Phi_self, zero_pow (Nat.succ_ne_zero m)]
  ring

private theorem conv_bound_seg1 {a' S₀ : ℝ} (ha' : 0 < a') (hS₀ : 0 ≤ S₀) :
    ∀ (m : ℕ) (α β : Fin m → ℝ) (_ : ∀ p, 0 ≤ α p) (_ : ∀ p, 0 ≤ β p)
      (_ : ∀ p, a' ≤ α p ∨ a' ≤ β p) (γ₀ : ℝ) (c : Fin (m + 1) → ℂ)
      (_ : ∀ g : Fin (m + 1),
        γ₀ + (∑ p : Fin m, if g.val ≤ p.val then α p else β p) ≤ (c g).re)
      (t₀ : ℝ) (_ : 0 ≤ t₀) (_ : t₀ ≤ S₀),
      Real.exp (-∑ p : Fin m, (α p * t₀ + β p * S₀)) *
          ‖exponentialConvolution (List.ofFn c) ((S₀ - t₀ : ℝ) : ℂ)‖ ≤
        Real.exp (-γ₀ * (S₀ - t₀)) * (seg1Phi a' S₀ t₀) ^ m / (m.factorial : ℝ)
  | 0, α, β, _, _, _, γ₀, c, hc, t₀, _, ht₀S => by
      have hfull : List.ofFn c = [c 0] := by rw [List.ofFn_succ, List.ofFn_zero]
      rw [hfull]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul,
        exponentialConvolution, Complex.norm_exp, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one]
      have hc0 := hc 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc0
      have hre : (-c 0 * ((S₀ - t₀ : ℝ) : ℂ)).re = -(c 0).re * (S₀ - t₀) := by
        simp [Complex.mul_re]
      rw [hre]
      apply Real.exp_le_exp.mpr
      have hsub : 0 ≤ S₀ - t₀ := sub_nonneg.mpr ht₀S
      nlinarith
  | m + 1, α, β, hα, hβ, hfast, γ₀, c, hc, t₀, ht₀0, ht₀S => by
      have ih := conv_bound_seg1 ha' hS₀ m (Fin.tail α) (Fin.tail β)
        (fun p => hα p.succ) (fun p => hβ p.succ) (fun p => hfast p.succ)
      rw [exponentialConvolution_ofFn_succ, norm_mul]
      have hsub_nonneg : 0 ≤ S₀ - t₀ := sub_nonneg.mpr ht₀S
      have hnorm_S : ‖((S₀ - t₀ : ℝ) : ℂ)‖ = S₀ - t₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nonneg]
      rw [hnorm_S, ← mul_assoc]
      let boundFn (t : ℝ) : ℝ :=
        Real.exp (-γ₀ * (S₀ - t₀)) *
          ((S₀ - t₀) * (Real.exp (-a' * (t₀ + (S₀ - t₀) * t)) + Real.exp (-a' * S₀)) *
            (seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t)) ^ m / (m.factorial : ℝ))
      have h_int_bound :
          Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) * (S₀ - t₀) *
            ‖∫ t in (0 : ℝ)..1,
              Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
                exponentialConvolution (List.ofFn (Fin.tail c))
                  (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))‖ ≤
          ∫ t in (0 : ℝ)..1, boundFn t := by
        have h_coeff_nonneg :
            0 ≤ Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) * (S₀ - t₀) :=
          mul_nonneg (Real.exp_nonneg _) hsub_nonneg
        have h_norm_int :
            ‖∫ t in (0 : ℝ)..1,
              Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
                exponentialConvolution (List.ofFn (Fin.tail c))
                  (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))‖ ≤
            ∫ t in (0 : ℝ)..1,
              ‖Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
                exponentialConvolution (List.ofFn (Fin.tail c))
                  (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
        have hF_cont : Continuous (fun t : ℝ =>
            Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c))
                (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))) := by
          have hconv_cont : Continuous (fun z : ℂ =>
              exponentialConvolution (List.ofFn (Fin.tail c)) z) :=
            continuousOn_univ.mp (analyticOnNhd_exponentialConvolution_const (Fin.tail c)).continuousOn
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul
            (hconv_cont.comp (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))
        have hbound_cont : Continuous boundFn := by
          dsimp [boundFn, seg1Phi]
          continuity
        calc
          Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) * (S₀ - t₀) *
              ‖∫ t in (0 : ℝ)..1,
                Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
                  exponentialConvolution (List.ofFn (Fin.tail c))
                    (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))‖ ≤
            Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) * (S₀ - t₀) *
              ∫ t in (0 : ℝ)..1,
                ‖Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
                  exponentialConvolution (List.ofFn (Fin.tail c))
                    (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))‖ :=
            mul_le_mul_of_nonneg_left h_norm_int h_coeff_nonneg
          _ = ∫ t in (0 : ℝ)..1,
              Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) * (S₀ - t₀) *
                ‖Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))) *
                  exponentialConvolution (List.ofFn (Fin.tail c))
                    (((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)))‖ :=
            (intervalIntegral.integral_const_mul _ _).symm
          _ ≤ ∫ t in (0 : ℝ)..1, boundFn t := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((hF_cont.norm.const_mul _).intervalIntegrable 0 1)
              (hbound_cont.intervalIntegrable 0 1) fun t ht => ?_
            let t₁ : ℝ := t₀ + (S₀ - t₀) * t
            have ht₁0 : 0 ≤ t₁ := by dsimp [t₁]; nlinarith [ht.1]
            have ht₁S : t₁ ≤ S₀ := by dsimp [t₁]; nlinarith [ht.2]
            have h_clock_eq : ((S₀ - t₀ : ℝ) : ℂ) * (1 - (t : ℂ)) = ((S₀ - t₁ : ℝ) : ℂ) := by
              dsimp [t₁]; push_cast; ring
            have hc_tail : ∀ g' : Fin (m + 1),
                (γ₀ + β 0) + (∑ p : Fin m, if g'.val ≤ p.val then Fin.tail α p else Fin.tail β p) ≤
                  (Fin.tail c g').re := by
              intro g'
              have hcg := hc g'.succ
              rw [Fin.sum_univ_succ] at hcg
              have h0_gt : ¬(g'.succ.val ≤ (0 : Fin (m + 1)).val) := by simp
              simp only [h0_gt, ↓reduceIte] at hcg
              have h_sum_eq :
                  (∑ i : Fin m, if g'.succ.val ≤ i.succ.val then α i.succ else β i.succ) =
                    ∑ p : Fin m, if g'.val ≤ p.val then Fin.tail α p else Fin.tail β p := by
                refine Finset.sum_congr rfl fun p _ => ?_
                simp [Fin.tail]
              have h_c_eq : (c g'.succ).re = (Fin.tail c g').re := rfl
              linarith
            have h_ih_t := ih (γ₀ + β 0) (Fin.tail c) hc_tail t₁ ht₁0 ht₁S
            have hc0_le : γ₀ + (α 0 + ∑ x : Fin m, α x.succ) ≤ (c 0).re := by
              have h := hc 0
              rw [Fin.sum_univ_succ] at h
              simpa [Fin.val_zero] using h
            have h_exp0 :
                Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) *
                  ‖Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ)))‖ ≤
                Real.exp (-γ₀ * (t₁ - t₀)) * Real.exp (-(α 0 * t₁ + β 0 * S₀)) *
                  Real.exp (-∑ p : Fin m, (Fin.tail α p * t₁ + Fin.tail β p * S₀)) := by
              rw [Complex.norm_exp]
              have hre0 : (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ))).re = -(c 0).re * (t₁ - t₀) := by
                dsimp [t₁]
                have : ((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ) = (((S₀ - t₀) * t : ℝ) : ℂ) := by push_cast; ring
                rw [this]
                simp [Complex.mul_re]
              rw [hre0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              rw [Fin.sum_univ_succ]
              have ht_diff : 0 ≤ t₁ - t₀ := by dsimp [t₁]; nlinarith [ht.1]
              have h_mul_le : (γ₀ + (α 0 + ∑ x : Fin m, α x.succ)) * (t₁ - t₀) ≤ (c 0).re * (t₁ - t₀) :=
                mul_le_mul_of_nonneg_right hc0_le ht_diff
              have h_sum_split :
                  (∑ x : Fin m, (α x.succ * t₀ + β x.succ * S₀)) +
                    (∑ x : Fin m, α x.succ) * (t₁ - t₀) =
                  ∑ x : Fin m, (Fin.tail α x * t₁ + Fin.tail β x * S₀) := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp [Fin.tail]
                ring
              linarith
            have h_rate0 : Real.exp (-(α 0 * t₁ + β 0 * S₀)) ≤
                Real.exp (-a' * t₁) + Real.exp (-a' * S₀) :=
              exp_neg_rate_le_add (hα 0) (hβ 0) (hfast 0) ht₁0 hS₀
            have h_gamma_le : Real.exp (-(γ₀ + β 0) * (S₀ - t₁)) ≤ Real.exp (-γ₀ * (S₀ - t₁)) := by
              apply Real.exp_le_exp.mpr
              have : 0 ≤ β 0 * (S₀ - t₁) := mul_nonneg (hβ 0) (sub_nonneg.mpr ht₁S)
              linarith
            rw [norm_mul, h_clock_eq]
            calc
              Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) * (S₀ - t₀) *
                  (‖Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ)))‖ *
                    ‖exponentialConvolution (List.ofFn (Fin.tail c)) ((S₀ - t₁ : ℝ) : ℂ)‖) =
                (S₀ - t₀) *
                  (Real.exp (-∑ p : Fin (m + 1), (α p * t₀ + β p * S₀)) *
                    ‖Complex.exp (-c 0 * (((S₀ - t₀ : ℝ) : ℂ) * (t : ℂ)))‖) *
                  ‖exponentialConvolution (List.ofFn (Fin.tail c)) ((S₀ - t₁ : ℝ) : ℂ)‖ := by ring
              _ ≤ (S₀ - t₀) *
                  (Real.exp (-γ₀ * (t₁ - t₀)) * Real.exp (-(α 0 * t₁ + β 0 * S₀)) *
                    Real.exp (-∑ p : Fin m, (Fin.tail α p * t₁ + Fin.tail β p * S₀))) *
                  ‖exponentialConvolution (List.ofFn (Fin.tail c)) ((S₀ - t₁ : ℝ) : ℂ)‖ := by
                gcongr
              _ = (S₀ - t₀) * Real.exp (-γ₀ * (t₁ - t₀)) * Real.exp (-(α 0 * t₁ + β 0 * S₀)) *
                  (Real.exp (-∑ p : Fin m, (Fin.tail α p * t₁ + Fin.tail β p * S₀)) *
                    ‖exponentialConvolution (List.ofFn (Fin.tail c)) ((S₀ - t₁ : ℝ) : ℂ)‖) := by ring
              _ ≤ (S₀ - t₀) * Real.exp (-γ₀ * (t₁ - t₀)) *
                  (Real.exp (-a' * t₁) + Real.exp (-a' * S₀)) *
                  (Real.exp (-(γ₀ + β 0) * (S₀ - t₁)) *
                    (seg1Phi a' S₀ t₁) ^ m / (m.factorial : ℝ)) := by
                have h_phi_nonneg : 0 ≤ (seg1Phi a' S₀ t₁) ^ m / (m.factorial : ℝ) :=
                  div_nonneg (pow_nonneg (seg1Phi_nonneg ha' ht₁S) _) (Nat.cast_nonneg _)
                gcongr
              _ ≤ (S₀ - t₀) * Real.exp (-γ₀ * (t₁ - t₀)) *
                  (Real.exp (-a' * t₁) + Real.exp (-a' * S₀)) *
                  (Real.exp (-γ₀ * (S₀ - t₁)) *
                    (seg1Phi a' S₀ t₁) ^ m / (m.factorial : ℝ)) := by
                have h_phi_nonneg : 0 ≤ (seg1Phi a' S₀ t₁) ^ m :=
                  pow_nonneg (seg1Phi_nonneg ha' ht₁S) _
                have h_sum_exp : 0 ≤ Real.exp (-a' * t₁) + Real.exp (-a' * S₀) := by positivity
                gcongr
              _ = boundFn t := by
                dsimp [boundFn, t₁]
                have hexp_comb :
                    Real.exp (-γ₀ * (t₀ + (S₀ - t₀) * t - t₀)) *
                      Real.exp (-γ₀ * (S₀ - (t₀ + (S₀ - t₀) * t))) =
                    Real.exp (-γ₀ * (S₀ - t₀)) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
                calc
                  (S₀ - t₀) * Real.exp (-γ₀ * (t₀ + (S₀ - t₀) * t - t₀)) *
                      (Real.exp (-a' * (t₀ + (S₀ - t₀) * t)) + Real.exp (-a' * S₀)) *
                      (Real.exp (-γ₀ * (S₀ - (t₀ + (S₀ - t₀) * t))) *
                        seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t) ^ m / (m.factorial : ℝ)) =
                    (Real.exp (-γ₀ * (t₀ + (S₀ - t₀) * t - t₀)) *
                      Real.exp (-γ₀ * (S₀ - (t₀ + (S₀ - t₀) * t)))) *
                      ((S₀ - t₀) * (Real.exp (-a' * (t₀ + (S₀ - t₀) * t)) + Real.exp (-a' * S₀)) *
                        seg1Phi a' S₀ (t₀ + (S₀ - t₀) * t) ^ m / (m.factorial : ℝ)) := by ring
                  _ = _ := by rw [hexp_comb]
      refine h_int_bound.trans ?_
      dsimp [boundFn]
      rw [intervalIntegral.integral_const_mul, integral_seg1Phi_step ha' m, mul_div_assoc]

private def seg3Psi (a' S₀ S' : ℝ) : ℝ :=
  (1 - Real.exp (-a' * S')) / a' + S' * Real.exp (-a' * S₀)

private theorem seg3Psi_zero (a' S₀ : ℝ) : seg3Psi a' S₀ 0 = 0 := by
  simp [seg3Psi]

private theorem seg3Psi_nonneg {a' S₀ S' : ℝ} (ha' : 0 < a') (hS' : 0 ≤ S') :
    0 ≤ seg3Psi a' S₀ S' := by
  unfold seg3Psi
  have h1 : -a' * S' ≤ 0 := by nlinarith
  have h2 : 0 ≤ 1 - Real.exp (-a' * S') :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr h1)
  positivity

private theorem seg3Psi_le {a' S₀ : ℝ} (ha' : 0 < a') :
    seg3Psi a' S₀ S₀ ≤ 1 / a' + S₀ * Real.exp (-a' * S₀) := by
  unfold seg3Psi
  have h1 : 1 - Real.exp (-a' * S₀) ≤ 1 := sub_le_self 1 (Real.exp_nonneg _)
  have h2 : (1 - Real.exp (-a' * S₀)) / a' ≤ 1 / a' :=
    div_le_div_of_nonneg_right h1 ha'.le
  linarith

private theorem hasDerivAt_seg3Psi {a' S₀ : ℝ} (ha' : 0 < a') (S' : ℝ) :
    HasDerivAt (seg3Psi a' S₀) (Real.exp (-a' * S') + Real.exp (-a' * S₀)) S' := by
  unfold seg3Psi
  have h1 : HasDerivAt (fun x : ℝ => -a' * x) (-a') S' := by
    simpa using (hasDerivAt_id S').const_mul (-a')
  have h2 : HasDerivAt (fun x : ℝ => (1 - Real.exp (-a' * x)) / a')
      ((0 - Real.exp (-a' * S') * (-a')) / a') S' :=
    ((hasDerivAt_const S' 1).sub h1.exp).div_const a'
  have h3 : HasDerivAt (fun x : ℝ => x * Real.exp (-a' * S₀))
      (1 * Real.exp (-a' * S₀)) S' :=
    (hasDerivAt_id S').mul_const (Real.exp (-a' * S₀))
  convert h2.add h3 using 1
  have ha'_ne : a' ≠ 0 := ha'.ne'
  field_simp [ha'_ne]
  ring

private theorem integral_seg3Psi_step {a' S₀ S' : ℝ} (ha' : 0 < a') (m : ℕ) :
    ∫ t in (0 : ℝ)..1,
      S' * (Real.exp (-a' * (S' * (1 - t))) + Real.exp (-a' * S₀)) *
        (seg3Psi a' S₀ (S' * (1 - t))) ^ m / (m.factorial : ℝ) =
      (seg3Psi a' S₀ S') ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let g (t : ℝ) : ℝ :=
    -(seg3Psi a' S₀ (S' * (1 - t))) ^ (m + 1) / ((m + 1).factorial : ℝ)
  let g' (t : ℝ) : ℝ :=
    S' * (Real.exp (-a' * (S' * (1 - t))) + Real.exp (-a' * S₀)) *
      (seg3Psi a' S₀ (S' * (1 - t))) ^ m / (m.factorial : ℝ)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have ht_lin : HasDerivAt (fun s : ℝ => S' * (1 - s)) (S' * (-1)) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul S'
    have hpsi := (hasDerivAt_seg3Psi (S₀ := S₀) ha' (S' * (1 - t))).comp t ht_lin
    have hpow : HasDerivAt g
        (-(((m + 1 : ℕ) : ℝ) * (seg3Psi a' S₀ (S' * (1 - t))) ^ (m + 1 - 1) *
          ((Real.exp (-a' * (S' * (1 - t))) + Real.exp (-a' * S₀)) * (S' * (-1)))) /
          ((m + 1).factorial : ℝ)) t :=
      ((hpsi.pow (m + 1)).neg).div_const ((m + 1).factorial : ℝ)
    convert hpow using 1
    dsimp [g']
    rw [Nat.factorial_succ]
    push_cast
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1_ne, hfac_ne]
  have hg'_cont : Continuous g' := by
    dsimp [g', seg3Psi]
    continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 1)]
  dsimp [g]
  simp only [sub_self, mul_zero, seg3Psi_zero, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_div,
    sub_zero, mul_one, zero_sub]
  ring

private theorem conv_bound_seg3 {a' S₀ : ℝ} (ha' : 0 < a') (hS₀ : 0 ≤ S₀) :
    ∀ (m : ℕ) (α β : Fin m → ℝ) (_ : ∀ p, 0 ≤ α p) (_ : ∀ p, 0 ≤ β p)
      (_ : ∀ p, a' ≤ α p ∨ a' ≤ β p) (γ₀ : ℝ) (c : Fin (m + 1) → ℂ)
      (_ : ∀ g : Fin (m + 1),
        γ₀ + (∑ p : Fin m, if g.val ≤ p.val then α p else β p) ≤ (c g).re)
      (S' : ℝ) (_ : 0 ≤ S') (_ : S' ≤ S₀),
      Real.exp (-∑ p : Fin m, α p * S₀) *
          ‖exponentialConvolution (List.ofFn c) (S' : ℂ)‖ ≤
        Real.exp (-γ₀ * S') * (seg3Psi a' S₀ S') ^ m / (m.factorial : ℝ)
  | 0, α, β, _, _, _, γ₀, c, hc, S', hS'0, _ => by
      have hfull : List.ofFn c = [c 0] := by rw [List.ofFn_succ, List.ofFn_zero]
      rw [hfull]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul,
        exponentialConvolution, Complex.norm_exp, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one]
      have hc0 := hc 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc0
      have hre : (-c 0 * (S' : ℂ)).re = -(c 0).re * S' := by
        simp [Complex.mul_re]
      rw [hre]
      apply Real.exp_le_exp.mpr
      nlinarith
  | m + 1, α, β, hα, hβ, hfast, γ₀, c, hc, S', hS'0, hS'S => by
      have ih := conv_bound_seg3 ha' hS₀ m (Fin.tail α) (Fin.tail β)
        (fun p => hα p.succ) (fun p => hβ p.succ) (fun p => hfast p.succ)
      rw [exponentialConvolution_ofFn_succ, norm_mul]
      have hnorm_S' : ‖(S' : ℂ)‖ = S' := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS'0]
      rw [hnorm_S', ← mul_assoc]
      let boundFn (t : ℝ) : ℝ :=
        Real.exp (-γ₀ * S') *
          (S' * (Real.exp (-a' * (S' * (1 - t))) + Real.exp (-a' * S₀)) *
            (seg3Psi a' S₀ (S' * (1 - t))) ^ m / (m.factorial : ℝ))
      have h_int_bound :
          Real.exp (-∑ p : Fin (m + 1), α p * S₀) * S' *
            ‖∫ t in (0 : ℝ)..1,
              Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ))) *
                exponentialConvolution (List.ofFn (Fin.tail c))
                  ((S' : ℂ) * (1 - (t : ℂ)))‖ ≤
          ∫ t in (0 : ℝ)..1, boundFn t := by
        have h_coeff_nonneg : 0 ≤ Real.exp (-∑ p : Fin (m + 1), α p * S₀) * S' :=
          mul_nonneg (Real.exp_nonneg _) hS'0
        have h_norm_int := intervalIntegral.norm_integral_le_integral_norm
          (μ := MeasureTheory.volume)
          (f := fun t : ℝ =>
            Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c)) ((S' : ℂ) * (1 - (t : ℂ))))
          zero_le_one
        have hF_cont : Continuous (fun t : ℝ =>
            Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c))
                ((S' : ℂ) * (1 - (t : ℂ)))) := by
          have hconv_cont : Continuous (fun z : ℂ =>
              exponentialConvolution (List.ofFn (Fin.tail c)) z) :=
            continuousOn_univ.mp (analyticOnNhd_exponentialConvolution_const (Fin.tail c)).continuousOn
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul
            (hconv_cont.comp (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))
        have hbound_cont : Continuous boundFn := by
          dsimp [boundFn, seg3Psi]
          continuity
        calc
          Real.exp (-∑ p : Fin (m + 1), α p * S₀) * S' *
              ‖∫ t in (0 : ℝ)..1,
                Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ))) *
                  exponentialConvolution (List.ofFn (Fin.tail c))
                    ((S' : ℂ) * (1 - (t : ℂ)))‖ ≤
            Real.exp (-∑ p : Fin (m + 1), α p * S₀) * S' *
              ∫ t in (0 : ℝ)..1,
                ‖Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ))) *
                  exponentialConvolution (List.ofFn (Fin.tail c))
                    ((S' : ℂ) * (1 - (t : ℂ)))‖ :=
            mul_le_mul_of_nonneg_left h_norm_int h_coeff_nonneg
          _ = ∫ t in (0 : ℝ)..1,
              Real.exp (-∑ p : Fin (m + 1), α p * S₀) * S' *
                ‖Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ))) *
                  exponentialConvolution (List.ofFn (Fin.tail c))
                    ((S' : ℂ) * (1 - (t : ℂ)))‖ :=
            (intervalIntegral.integral_const_mul _ _).symm
          _ ≤ ∫ t in (0 : ℝ)..1, boundFn t := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((hF_cont.norm.const_mul _).intervalIntegrable 0 1)
              (hbound_cont.intervalIntegrable 0 1) fun t ht => ?_
            let S'' : ℝ := S' * (1 - t)
            have hS''0 : 0 ≤ S'' := by dsimp [S'']; exact mul_nonneg hS'0 (sub_nonneg.mpr ht.2)
            have hS''S : S'' ≤ S₀ := by
              dsimp [S'']
              calc
                S' * (1 - t) ≤ S' * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hS'0
                _ ≤ S₀ := by linarith
            have h_clock_eq : (S' : ℂ) * (1 - (t : ℂ)) = (S'' : ℂ) := by
              dsimp [S'']; push_cast; ring
            have hc_tail : ∀ g' : Fin (m + 1),
                (γ₀ + β 0) + (∑ p : Fin m, if g'.val ≤ p.val then Fin.tail α p else Fin.tail β p) ≤
                  (Fin.tail c g').re := by
              intro g'
              have hcg := hc g'.succ
              rw [Fin.sum_univ_succ] at hcg
              have h0_gt : ¬(g'.succ.val ≤ (0 : Fin (m + 1)).val) := by simp
              simp only [h0_gt, ↓reduceIte] at hcg
              have h_sum_eq :
                  (∑ i : Fin m, if g'.succ.val ≤ i.succ.val then α i.succ else β i.succ) =
                    ∑ p : Fin m, if g'.val ≤ p.val then Fin.tail α p else Fin.tail β p := by
                refine Finset.sum_congr rfl fun p _ => ?_
                simp [Fin.tail]
              have h_c_eq : (c g'.succ).re = (Fin.tail c g').re := rfl
              linarith
            have h_ih_t := ih (γ₀ + β 0) (Fin.tail c) hc_tail S'' hS''0 hS''S
            have hc0_le : γ₀ ≤ (c 0).re := by
              have h0 := hc 0
              have hsum_nonneg : 0 ≤ ∑ p : Fin (m + 1), if (0 : Fin (m + 2)).val ≤ p.val then α p else β p := by
                refine Finset.sum_nonneg fun p _ => ?_
                simp [hα p]
              linarith
            have h_exp0 :
                ‖Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ)))‖ ≤ Real.exp (-γ₀ * (S' * t)) := by
              rw [Complex.norm_exp]
              have hre0 : (-c 0 * ((S' : ℂ) * (t : ℂ))).re = -(c 0).re * (S' * t) := by
                have : (S' : ℂ) * (t : ℂ) = ((S' * t : ℝ) : ℂ) := by push_cast; ring
                rw [this]
                simp [Complex.mul_re]
              rw [hre0]
              apply Real.exp_le_exp.mpr
              have hSt : 0 ≤ S' * t := mul_nonneg hS'0 ht.1
              nlinarith
            have h_sum_alpha :
                Real.exp (-∑ p : Fin (m + 1), α p * S₀) =
                  Real.exp (-α 0 * S₀) * Real.exp (-∑ p : Fin m, Fin.tail α p * S₀) := by
              rw [← Real.exp_add, Fin.sum_univ_succ]
              congr 1
              dsimp [Fin.tail]
              ring
            have h_rate0 : Real.exp (-(β 0 * S'' + α 0 * S₀)) ≤
                Real.exp (-a' * S'') + Real.exp (-a' * S₀) :=
              exp_neg_rate_le_add (hβ 0) (hα 0) ( Or.symm (hfast 0) ) hS''0 hS₀
            rw [norm_mul, h_clock_eq, h_sum_alpha]
            calc
              Real.exp (-α 0 * S₀) * Real.exp (-∑ p : Fin m, Fin.tail α p * S₀) * S' *
                  (‖Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ)))‖ *
                    ‖exponentialConvolution (List.ofFn (Fin.tail c)) (S'' : ℂ)‖) =
                S' * Real.exp (-α 0 * S₀) * ‖Complex.exp (-c 0 * ((S' : ℂ) * (t : ℂ)))‖ *
                  (Real.exp (-∑ p : Fin m, Fin.tail α p * S₀) *
                    ‖exponentialConvolution (List.ofFn (Fin.tail c)) (S'' : ℂ)‖) := by ring
              _ ≤ S' * Real.exp (-α 0 * S₀) * Real.exp (-γ₀ * (S' * t)) *
                  (Real.exp (-(γ₀ + β 0) * S'') *
                    (seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ)) := by
                have h_psi_nonneg : 0 ≤ (seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ) :=
                  div_nonneg (pow_nonneg (seg3Psi_nonneg ha' hS''0) _) (Nat.cast_nonneg _)
                gcongr
              _ = S' * Real.exp (-γ₀ * S') * Real.exp (-(β 0 * S'' + α 0 * S₀)) *
                  ((seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ)) := by
                have hexp_comb :
                    Real.exp (-α 0 * S₀) * Real.exp (-γ₀ * (S' * t)) * Real.exp (-(γ₀ + β 0) * S'') =
                    Real.exp (-γ₀ * S') * Real.exp (-(β 0 * S'' + α 0 * S₀)) := by
                  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                  congr 1
                  dsimp [S'']
                  ring
                calc
                  S' * Real.exp (-α 0 * S₀) * Real.exp (-γ₀ * (S' * t)) *
                      (Real.exp (-(γ₀ + β 0) * S'') *
                        (seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ)) =
                    S' * (Real.exp (-α 0 * S₀) * Real.exp (-γ₀ * (S' * t)) *
                      Real.exp (-(γ₀ + β 0) * S'')) *
                      ((seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ)) := by ring
                  _ = _ := by rw [hexp_comb]; ring
              _ ≤ S' * Real.exp (-γ₀ * S') *
                  (Real.exp (-a' * S'') + Real.exp (-a' * S₀)) *
                  ((seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ)) := by
                have h_psi_nonneg : 0 ≤ (seg3Psi a' S₀ S'') ^ m / (m.factorial : ℝ) :=
                  div_nonneg (pow_nonneg (seg3Psi_nonneg ha' hS''0) _) (Nat.cast_nonneg _)
                gcongr
              _ = boundFn t := by
                dsimp [boundFn, S'']
                ring
      refine h_int_bound.trans ?_
      dsimp [boundFn]
      rw [intervalIntegral.integral_const_mul, integral_seg3Psi_step ha' m, mul_div_assoc]

private theorem integral_one_sub_pow_div_factorial (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m / (m.factorial : ℝ) =
      1 / ((m + 1).factorial : ℝ) := by
  let g (t : ℝ) : ℝ := -(1 - t) ^ (m + 1) / ((m + 1).factorial : ℝ)
  let g' (t : ℝ) : ℝ := (1 - t) ^ m / (m.factorial : ℝ)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have ht_lin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpow : HasDerivAt g
        (-(((m + 1 : ℕ) : ℝ) * (1 - t) ^ (m + 1 - 1) * (-1)) /
          ((m + 1).factorial : ℝ)) t :=
      ((ht_lin.pow (m + 1)).neg).div_const ((m + 1).factorial : ℝ)
    convert hpow using 1
    dsimp [g']
    rw [Nat.factorial_succ]
    push_cast
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1_ne, hfac_ne]
  have hg'_cont : Continuous g' := by
    dsimp [g']
    continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 1)]
  dsimp [g]
  simp only [sub_self, sub_zero, one_pow, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_div,
    zero_sub]
  ring

private theorem conv_bound_seg2 :
    ∀ (m : ℕ) (Z : ℂ) (γ₀ : ℝ) (c : Fin (m + 1) → ℂ)
      (_ : ∀ g : Fin (m + 1), γ₀ ≤ (c g * Z).re),
      ‖exponentialConvolution (List.ofFn c) Z‖ ≤
        Real.exp (-γ₀) * ‖Z‖ ^ m / (m.factorial : ℝ)
  | 0, Z, γ₀, c, hc => by
      have hfull : List.ofFn c = [c 0] := by rw [List.ofFn_succ, List.ofFn_zero]
      rw [hfull]
      simp only [exponentialConvolution, Complex.norm_exp, neg_mul, Complex.neg_re,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact Real.exp_le_exp.mpr (neg_le_neg (hc 0))
  | m + 1, Z, γ₀, c, hc => by
      rw [exponentialConvolution_ofFn_succ, norm_mul]
      let boundFn (t : ℝ) : ℝ :=
        Real.exp (-γ₀) * ‖Z‖ ^ m * ((1 - t) ^ m / (m.factorial : ℝ))
      have h_int_bound :
          ‖∫ t in (0 : ℝ)..1,
            Complex.exp (-c 0 * (Z * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c)) (Z * (1 - (t : ℂ)))‖ ≤
          ∫ t in (0 : ℝ)..1, boundFn t := by
        have h_norm_int := intervalIntegral.norm_integral_le_integral_norm
          (μ := MeasureTheory.volume)
          (f := fun t : ℝ =>
            Complex.exp (-c 0 * (Z * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c)) (Z * (1 - (t : ℂ))))
          zero_le_one
        have hF_cont : Continuous (fun t : ℝ =>
            Complex.exp (-c 0 * (Z * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c)) (Z * (1 - (t : ℂ)))) := by
          have hconv_cont : Continuous (fun z : ℂ =>
              exponentialConvolution (List.ofFn (Fin.tail c)) z) :=
            continuousOn_univ.mp (analyticOnNhd_exponentialConvolution_const (Fin.tail c)).continuousOn
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul
            (hconv_cont.comp (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))
        have hbound_cont : Continuous boundFn := by
          dsimp [boundFn]
          continuity
        refine h_norm_int.trans (intervalIntegral.integral_mono_on zero_le_one
          (hF_cont.norm.intervalIntegrable 0 1) (hbound_cont.intervalIntegrable 0 1) fun t ht => ?_)
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hc_tail : ∀ g' : Fin (m + 1),
            γ₀ * (1 - t) ≤ (Fin.tail c g' * (Z * (1 - (t : ℂ)))).re := by
          intro g'
          have hre : (Fin.tail c g' * (Z * (1 - (t : ℂ)))).re = (c g'.succ * Z).re * (1 - t) := by
            have : Fin.tail c g' * (Z * (1 - (t : ℂ))) = (c g'.succ * Z) * ((1 - t : ℝ) : ℂ) := by
              dsimp [Fin.tail]; push_cast; ring
            rw [this]
            simp [Complex.mul_re]
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hc g'.succ) ht1
        have h_ih_t := conv_bound_seg2 m (Z * (1 - (t : ℂ))) (γ₀ * (1 - t)) (Fin.tail c) hc_tail
        have h_exp0 : ‖Complex.exp (-c 0 * (Z * (t : ℂ)))‖ ≤ Real.exp (-(γ₀ * t)) := by
          rw [Complex.norm_exp]
          have hre0 : (-c 0 * (Z * (t : ℂ))).re = -(c 0 * Z).re * t := by
            have : -c 0 * (Z * (t : ℂ)) = -(c 0 * Z) * (t : ℂ) := by ring
            rw [this]
            simp [Complex.mul_re]
            ring
          rw [hre0]
          apply Real.exp_le_exp.mpr
          nlinarith [hc 0]
        have hnorm_Z_sub : ‖Z * (1 - (t : ℂ))‖ = ‖Z‖ * (1 - t) := by
          have : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
          rw [norm_mul, this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht1]
        rw [norm_mul]
        calc
          ‖Complex.exp (-c 0 * (Z * (t : ℂ)))‖ *
              ‖exponentialConvolution (List.ofFn (Fin.tail c)) (Z * (1 - (t : ℂ)))‖ ≤
            Real.exp (-(γ₀ * t)) *
              (Real.exp (-(γ₀ * (1 - t))) * ‖Z * (1 - (t : ℂ))‖ ^ m / (m.factorial : ℝ)) :=
            mul_le_mul h_exp0 h_ih_t (norm_nonneg _) (Real.exp_nonneg _)
          _ = boundFn t := by
            dsimp [boundFn]
            rw [hnorm_Z_sub, mul_pow]
            have hexp : Real.exp (-(γ₀ * t)) * Real.exp (-(γ₀ * (1 - t))) = Real.exp (-γ₀) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc
              Real.exp (-(γ₀ * t)) *
                  (Real.exp (-(γ₀ * (1 - t))) * (‖Z‖ ^ m * (1 - t) ^ m) / (m.factorial : ℝ)) =
                (Real.exp (-(γ₀ * t)) * Real.exp (-(γ₀ * (1 - t)))) *
                  ‖Z‖ ^ m * ((1 - t) ^ m / (m.factorial : ℝ)) := by ring
              _ = _ := by rw [hexp]
      calc
        ‖Z‖ * ‖∫ t in (0 : ℝ)..1,
            Complex.exp (-c 0 * (Z * (t : ℂ))) *
              exponentialConvolution (List.ofFn (Fin.tail c)) (Z * (1 - (t : ℂ)))‖ ≤
          ‖Z‖ * ∫ t in (0 : ℝ)..1, boundFn t :=
          mul_le_mul_of_nonneg_left h_int_bound (norm_nonneg Z)
        _ = ‖Z‖ * (Real.exp (-γ₀) * ‖Z‖ ^ m * (1 / ((m + 1).factorial : ℝ))) := by
          dsimp [boundFn]
          rw [intervalIntegral.integral_const_mul, integral_one_sub_pow_div_factorial]
        _ = Real.exp (-γ₀) * ‖Z‖ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          rw [pow_succ]
          ring

private theorem sum_div_factorial_mul_div_factorial (n : ℕ) (X Y : ℝ) :
    (∑ k : Fin (n + 1),
      (X ^ k.val / (k.val.factorial : ℝ)) *
        (Y ^ (n - k.val) / ((n - k.val).factorial : ℝ))) =
      (X + Y) ^ n / (n.factorial : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (X ^ i / (i.factorial : ℝ)) * (Y ^ (n - i) / ((n - i).factorial : ℝ))) (n + 1)]
  rw [add_pow X Y n, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
  have h1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h2 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) h3, ← hchoose]
  ring

private def takeEvents {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) : Fin k.val → ℝ :=
  fun i => f ⟨i.val, by omega⟩

private def dropEvents {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) : Fin (n - k.val) → ℝ :=
  fun i => f ⟨k.val + i.val, by omega⟩

private theorem sum_fin_split {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) :
    (∑ p : Fin n, f p) =
      (∑ p : Fin k.val, takeEvents f k p) + ∑ p : Fin (n - k.val), dropEvents f k p := by
  let g (i : ℕ) : ℝ := if h : i < n then f ⟨i, h⟩ else 0
  have h1 : (∑ p : Fin n, f p) = ∑ i ∈ Finset.range n, g i := by
    rw [← Fin.sum_univ_eq_sum_range g n]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [g, p.isLt]
  have h2 : (∑ p : Fin k.val, takeEvents f k p) = ∑ i ∈ Finset.range k.val, g i := by
    rw [← Fin.sum_univ_eq_sum_range g k.val]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : p.val < n := by omega
    simp [g, hp, takeEvents]
  have h3 : (∑ p : Fin (n - k.val), dropEvents f k p) =
      ∑ i ∈ Finset.range (n - k.val), g (k.val + i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g (k.val + i)) (n - k.val)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : k.val + p.val < n := by omega
    simp [g, hp, dropEvents]
  have hk_add : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  rw [h1, h2, h3, ← Finset.sum_range_add g k.val (n - k.val), hk_add]

private theorem sum_rate_takeFin {n : ℕ} (α β : Fin n → ℝ) (k : Fin (n + 1))
    (g : Fin (k.val + 1)) :
    (∑ p : Fin n, if g.val ≤ p.val then α p else β p) =
      (∑ p : Fin (n - k.val), dropEvents α k p) +
        ∑ p : Fin k.val, if g.val ≤ p.val then takeEvents α k p else takeEvents β k p := by
  rw [sum_fin_split (fun p => if g.val ≤ p.val then α p else β p) k, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hle : g.val ≤ k.val + p.val := by omega
    simp [dropEvents, hle]

private theorem sum_rate_dropFin {n : ℕ} (α β : Fin n → ℝ) (k : Fin (n + 1))
    (g : Fin (n - k.val + 1)) :
    (∑ p : Fin n, if k.val + g.val ≤ p.val then α p else β p) =
      (∑ p : Fin k.val, takeEvents β k p) +
        ∑ p : Fin (n - k.val), if g.val ≤ p.val then dropEvents α k p else dropEvents β k p := by
  rw [sum_fin_split (fun p => if k.val + g.val ≤ p.val then α p else β p) k]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hnot : ¬(k.val + g.val ≤ p.val) := by omega
    simp [takeEvents, hnot]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [dropEvents]

private theorem exp_neg_sum_add_le_pow {m : ℕ} {a' S₀ : ℝ} (hS₀ : 0 ≤ S₀)
    (α β : Fin m → ℝ) (hα : ∀ p, 0 ≤ α p) (hβ : ∀ p, 0 ≤ β p)
    (hfast : ∀ p, a' ≤ α p ∨ a' ≤ β p) :
    Real.exp (-∑ p : Fin m, (α p + β p) * S₀) ≤ (Real.exp (-a' * S₀)) ^ m := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h_sum : (m : ℝ) * (a' * S₀) ≤ ∑ p : Fin m, (α p + β p) * S₀ := by
    have h1 : (m : ℝ) * (a' * S₀) = ∑ _ : Fin m, a' * S₀ := by
      simp [Finset.sum_const]
    rw [h1]
    refine Finset.sum_le_sum fun p _ => ?_
    have hp : a' ≤ α p + β p := by
      rcases hfast p with h | h <;> linarith [hα p, hβ p]
    exact mul_le_mul_of_nonneg_right hp hS₀
  linarith

private theorem conv_bound_three_seg {r : ℕ} {a' S₀ δ₁ δ₂ : ℝ} (ha' : 0 < a') (hS₀ : 0 ≤ S₀)
    (α β : Fin r → ℝ) (hα : ∀ p, 0 ≤ α p) (hβ : ∀ p, 0 ≤ β p)
    (hfast : ∀ p, a' ≤ α p ∨ a' ≤ β p) (L : ℂ) (c : Fin (r + 1) → ℂ)
    (hc_re : ∀ g : Fin (r + 1),
      -δ₁ + (∑ p : Fin r, if g.val ≤ p.val then α p else β p) ≤ (c g).re)
    (hc_mid : ∀ g : Fin (r + 1), -δ₂ ≤ (c g * (L - 2 * (S₀ : ℂ))).re) :
    ‖exponentialConvolution (List.ofFn c) L‖ ≤
      Real.exp (2 * δ₁ * S₀ + δ₂) *
        (2 / a' + (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * Real.exp (-a' * S₀)) ^ r /
        (r.factorial : ℝ) := by
  let Z : ℂ := L - 2 * (S₀ : ℂ)
  let A : ℝ := 1 / a' + S₀ * Real.exp (-a' * S₀)
  let B : ℝ := Real.exp (-a' * S₀) * ‖Z‖
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hL_split : L = (S₀ : ℂ) + (Z + (S₀ : ℂ)) := by dsimp [Z]; ring
  conv_lhs => rw [hL_split, exponentialConvolution_add]
  have h_outer_norm :
      ‖∑ k₁ : Fin (r + 1),
        exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ) *
          exponentialConvolution (List.ofFn (dropFin c k₁)) (Z + (S₀ : ℂ))‖ ≤
      ∑ k₁ : Fin (r + 1),
        ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
          ‖exponentialConvolution (List.ofFn (dropFin c k₁)) (Z + (S₀ : ℂ))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => ?_)
    rw [norm_mul]
  have h_term_le : ∀ k₁ : Fin (r + 1),
      ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
        ‖exponentialConvolution (List.ofFn (dropFin c k₁)) (Z + (S₀ : ℂ))‖ ≤
      Real.exp (2 * δ₁ * S₀ + δ₂) *
        ((A ^ k₁.val / (k₁.val.factorial : ℝ)) *
          ((B + A) ^ (r - k₁.val) / ((r - k₁.val).factorial : ℝ))) := by
    intro k₁
    rw [exponentialConvolution_add (r - k₁.val) (dropFin c k₁) Z (S₀ : ℂ)]
    have h_inner_norm :
        ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
          ‖∑ k₂ : Fin (r - k₁.val + 1),
            exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z *
              exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖ ≤
        ∑ k₂ : Fin (r - k₁.val + 1),
          ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
            ‖exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z‖ *
            ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖ := by
      calc
        ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
            ‖∑ k₂ : Fin (r - k₁.val + 1),
              exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z *
                exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖ ≤
          ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
            ∑ k₂ : Fin (r - k₁.val + 1),
              (‖exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z‖ *
                ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => le_of_eq (norm_mul _ _))
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          ring
    have h_inner_term : ∀ k₂ : Fin (r - k₁.val + 1),
        ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
          ‖exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z‖ *
          ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖ ≤
        Real.exp (2 * δ₁ * S₀ + δ₂) * (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
          ((B ^ k₂.val / (k₂.val.factorial : ℝ)) *
            (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ))) := by
      intro k₂
      let α₁ := takeEvents α k₁
      let β₁ := takeEvents β k₁
      let α' := dropEvents α k₁
      let β' := dropEvents β k₁
      let α₂ := takeEvents α' k₂
      let β₂ := takeEvents β' k₂
      let α₃ := dropEvents α' k₂
      let β₃ := dropEvents β' k₂
      have hc1 : ∀ g : Fin (k₁.val + 1),
          (-δ₁ + ∑ p : Fin (r - k₁.val), α' p) +
            (∑ p : Fin k₁.val, if g.val ≤ p.val then α₁ p else β₁ p) ≤
            (takeFin c k₁ g).re := by
        intro g
        have h := hc_re ⟨g.val, by omega⟩
        rw [sum_rate_takeFin α β k₁ g] at h
        change -δ₁ + ((∑ p : Fin (r - k₁.val), α' p) +
            ∑ p : Fin k₁.val, if g.val ≤ p.val then α₁ p else β₁ p) ≤
          (takeFin c k₁ g).re at h
        linarith
      have h_seg1 := conv_bound_seg1 ha' hS₀ k₁.val α₁ β₁
        (fun p => hα _) (fun p => hβ _) (fun p => hfast _)
        (-δ₁ + ∑ p : Fin (r - k₁.val), α' p) (takeFin c k₁) hc1 0 le_rfl hS₀
      simp only [mul_zero, zero_add, sub_zero] at h_seg1
      have h_seg1_A :
          Real.exp (-∑ p : Fin k₁.val, β₁ p * S₀) *
            ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ ≤
          Real.exp (-(-δ₁ + ∑ p : Fin (r - k₁.val), α' p) * S₀) *
            (A ^ k₁.val / (k₁.val.factorial : ℝ)) := by
        refine h_seg1.trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (seg1Phi_nonneg ha' hS₀) (seg1Phi_zero_le ha') _)
          (Nat.cast_nonneg _)
      have hc2 : ∀ g : Fin (k₂.val + 1),
          -δ₂ ≤ (takeFin (dropFin c k₁) k₂ g * Z).re := by
        intro g
        exact hc_mid ⟨k₁.val + g.val, by omega⟩
      have h_seg2 := conv_bound_seg2 k₂.val Z (-δ₂) (takeFin (dropFin c k₁) k₂) hc2
      simp only [neg_neg] at h_seg2
      have hc3 : ∀ g : Fin (r - k₁.val - k₂.val + 1),
          (-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p) +
            (∑ p : Fin (r - k₁.val - k₂.val), if g.val ≤ p.val then α₃ p else β₃ p) ≤
            (dropFin (dropFin c k₁) k₂ g).re := by
        intro g
        have h := hc_re ⟨k₁.val + (k₂.val + g.val), by omega⟩
        rw [sum_rate_dropFin α β k₁ ⟨k₂.val + g.val, by omega⟩] at h
        change -δ₁ + ((∑ p : Fin k₁.val, β₁ p) +
            ∑ p : Fin (r - k₁.val), if k₂.val + g.val ≤ p.val then α' p else β' p) ≤
          (dropFin (dropFin c k₁) k₂ g).re at h
        rw [sum_rate_dropFin α' β' k₂ g] at h
        linarith
      have h_seg3 := conv_bound_seg3 ha' hS₀ (r - k₁.val - k₂.val) α₃ β₃
        (fun p => hα _) (fun p => hβ _) (fun p => hfast _)
        (-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p)
        (dropFin (dropFin c k₁) k₂) hc3 S₀ hS₀ le_rfl
      have h_seg3_A :
          Real.exp (-∑ p : Fin (r - k₁.val - k₂.val), α₃ p * S₀) *
            ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖ ≤
          Real.exp (-(-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p) * S₀) *
            (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)) := by
        refine h_seg3.trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (seg3Psi_nonneg ha' hS₀) (seg3Psi_le ha') _)
          (Nat.cast_nonneg _)
      have h_alpha'_split :
          (∑ p : Fin (r - k₁.val), α' p) =
            (∑ p : Fin k₂.val, α₂ p) + ∑ p : Fin (r - k₁.val - k₂.val), α₃ p :=
        sum_fin_split α' k₂
      have h_mid_exp := exp_neg_sum_add_le_pow hS₀ α₂ β₂
        (fun p => hα _) (fun p => hβ _) (fun p => hfast _)
      let P_fac : ℝ :=
        Real.exp (-∑ p : Fin k₁.val, β₁ p * S₀) *
          Real.exp (-∑ p : Fin (r - k₁.val - k₂.val), α₃ p * S₀)
      have hP_pos : 0 < P_fac := by dsimp [P_fac]; positivity
      rw [← mul_le_mul_iff_right₀ hP_pos]
      have h_lhs_rearr :
          P_fac *
            (‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
              ‖exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z‖ *
              ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖) =
          (Real.exp (-∑ p : Fin k₁.val, β₁ p * S₀) *
            ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖) *
            ‖exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z‖ *
            (Real.exp (-∑ p : Fin (r - k₁.val - k₂.val), α₃ p * S₀) *
              ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖) := by
        dsimp [P_fac]; ring
      rw [h_lhs_rearr]
      have h_prod123 :
          (Real.exp (-∑ p : Fin k₁.val, β₁ p * S₀) *
            ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖) *
            ‖exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z‖ *
            (Real.exp (-∑ p : Fin (r - k₁.val - k₂.val), α₃ p * S₀) *
              ‖exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖) ≤
          (Real.exp (-(-δ₁ + ∑ p : Fin (r - k₁.val), α' p) * S₀) *
            (A ^ k₁.val / (k₁.val.factorial : ℝ))) *
            (Real.exp δ₂ * ‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ)) *
            (Real.exp (-(-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p) * S₀) *
              (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ))) := by
        have h12 := mul_le_mul h_seg1_A h_seg2 (norm_nonneg _) (by positivity)
        exact mul_le_mul h12 h_seg3_A (by positivity) (by positivity)
      refine h_prod123.trans ?_
      have h_exp_ident :
          Real.exp (-(-δ₁ + ∑ p : Fin (r - k₁.val), α' p) * S₀) *
            Real.exp δ₂ *
            Real.exp (-(-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p) * S₀) =
          P_fac * Real.exp (2 * δ₁ * S₀ + δ₂) *
            Real.exp (-∑ p : Fin k₂.val, (α₂ p + β₂ p) * S₀) := by
        dsimp [P_fac]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [h_alpha'_split, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_add_distrib]
        ring
      have h_B_pow :
          (Real.exp (-a' * S₀)) ^ k₂.val * (‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ)) =
            B ^ k₂.val / (k₂.val.factorial : ℝ) := by
        dsimp [B]
        rw [mul_pow, mul_div_assoc]
      calc
        (Real.exp (-(-δ₁ + ∑ p : Fin (r - k₁.val), α' p) * S₀) *
            (A ^ k₁.val / (k₁.val.factorial : ℝ))) *
            (Real.exp δ₂ * ‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ)) *
            (Real.exp (-(-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p) * S₀) *
              (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ))) =
          (Real.exp (-(-δ₁ + ∑ p : Fin (r - k₁.val), α' p) * S₀) *
            Real.exp δ₂ *
            Real.exp (-(-δ₁ + (∑ p : Fin k₁.val, β₁ p) + ∑ p : Fin k₂.val, β₂ p) * S₀)) *
            (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)) *
            (‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ)) := by ring
        _ = P_fac * Real.exp (2 * δ₁ * S₀ + δ₂) *
            (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)) *
            (Real.exp (-∑ p : Fin k₂.val, (α₂ p + β₂ p) * S₀) *
              (‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ))) := by
          rw [h_exp_ident]
          ring
        _ ≤ P_fac * Real.exp (2 * δ₁ * S₀ + δ₂) *
            (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)) *
            ((Real.exp (-a' * S₀)) ^ k₂.val *
              (‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ))) := by
          have : 0 ≤ P_fac * Real.exp (2 * δ₁ * S₀ + δ₂) *
              (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
              (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)) := by positivity
          have : 0 ≤ ‖Z‖ ^ k₂.val / (k₂.val.factorial : ℝ) := by positivity
          gcongr
        _ = P_fac *
            (Real.exp (2 * δ₁ * S₀ + δ₂) * (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
              (B ^ k₂.val / (k₂.val.factorial : ℝ) *
                (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)))) := by
          rw [h_B_pow]
          ring
    calc
      ‖exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ)‖ *
          ‖∑ k₂ : Fin (r - k₁.val + 1),
            exponentialConvolution (List.ofFn (takeFin (dropFin c k₁) k₂)) Z *
              exponentialConvolution (List.ofFn (dropFin (dropFin c k₁) k₂)) (S₀ : ℂ)‖ ≤
        ∑ k₂ : Fin (r - k₁.val + 1),
          (Real.exp (2 * δ₁ * S₀ + δ₂) * (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            ((B ^ k₂.val / (k₂.val.factorial : ℝ)) *
              (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)))) :=
        h_inner_norm.trans (Finset.sum_le_sum fun k₂ _ => h_inner_term k₂)
      _ = Real.exp (2 * δ₁ * S₀ + δ₂) * (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
          ∑ k₂ : Fin (r - k₁.val + 1),
            (B ^ k₂.val / (k₂.val.factorial : ℝ)) *
              (A ^ (r - k₁.val - k₂.val) / ((r - k₁.val - k₂.val).factorial : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
      _ = Real.exp (2 * δ₁ * S₀ + δ₂) *
          ((A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            ((B + A) ^ (r - k₁.val) / ((r - k₁.val).factorial : ℝ))) := by
        rw [sum_div_factorial_mul_div_factorial (r - k₁.val) B A, mul_assoc]
  calc
    ‖∑ k₁ : Fin (r + 1),
        exponentialConvolution (List.ofFn (takeFin c k₁)) (S₀ : ℂ) *
          exponentialConvolution (List.ofFn (dropFin c k₁)) (Z + (S₀ : ℂ))‖ ≤
      ∑ k₁ : Fin (r + 1),
        Real.exp (2 * δ₁ * S₀ + δ₂) *
          ((A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            ((B + A) ^ (r - k₁.val) / ((r - k₁.val).factorial : ℝ))) :=
      h_outer_norm.trans (Finset.sum_le_sum fun k₁ _ => h_term_le k₁)
    _ = Real.exp (2 * δ₁ * S₀ + δ₂) *
        ∑ k₁ : Fin (r + 1),
          (A ^ k₁.val / (k₁.val.factorial : ℝ)) *
            ((B + A) ^ (r - k₁.val) / ((r - k₁.val).factorial : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ = Real.exp (2 * δ₁ * S₀ + δ₂) * ((A + (B + A)) ^ r / (r.factorial : ℝ)) := by
      rw [sum_div_factorial_mul_div_factorial r A (B + A)]
    _ = Real.exp (2 * δ₁ * S₀ + δ₂) *
        (2 / a' + (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * Real.exp (-a' * S₀)) ^ r /
        (r.factorial : ℝ) := by
      rw [mul_div_assoc]
      congr 2
      dsimp [A, B, Z]
      ring

/-! ### Section 3: Cost bounds on `mixedSmallClocks` and weight bound on `mixedSmallOuterBox` -/

private def eventAlpha (S : MixedSpec) (T : OrderedMixedTree S) (parent : Fin T.eventCount) : ℝ :=
  (mixedLeftCost S false (T.index parent) : ℝ) / 2

private def eventBeta (S : MixedSpec) (T : OrderedMixedTree S) (parent : Fin T.eventCount) : ℝ :=
  (mixedRightCost S false (T.index parent) : ℝ) / 2

private theorem eventAlpha_nonneg {S : MixedSpec} (hS : MixedSmallZeroRates S)
    (T : OrderedMixedTree S) (p : Fin T.eventCount) :
    0 ≤ eventAlpha S T p := by
  unfold eventAlpha mixedLeftCost
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) zero_le_two
  exact mul_nonneg (by exact_mod_cast (hS.1 j).1) (Nat.cast_nonneg _)

private theorem eventBeta_nonneg {S : MixedSpec} (hS : MixedSmallZeroRates S)
    (T : OrderedMixedTree S) (p : Fin T.eventCount) :
    0 ≤ eventBeta S T p := by
  unfold eventBeta mixedRightCost
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) zero_le_two
  exact mul_nonneg (by exact_mod_cast (hS.2.1 j).1) (Nat.cast_nonneg _)

private theorem event_fast_rate {S : MixedSpec} (hS : MixedSmallZeroRates S)
    (T : OrderedMixedTree S) (p : Fin T.eventCount) :
    S.fastLower / 4 ≤ eventAlpha S T p ∨ S.fastLower / 4 ≤ eventBeta S T p := by
  rcases T.fast_event p with ⟨j, hj_fast, hj_pos⟩ | ⟨j, hj_fast, hj_pos⟩
  · left
    unfold eventAlpha mixedLeftCost
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
    have hj_ge_1 : (1 : ℝ) ≤ (T.index p (Fin.castAdd S.right.count j) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hj_pos))
    have hj_rate : S.fastLower / 2 ≤ (S.left.intercept j : ℝ) := hS.2.2.1 j hj_fast
    have h_single : S.fastLower / 2 ≤
        ∑ i : Fin S.left.count,
          (S.left.intercept i : ℝ) * (T.index p (Fin.castAdd S.right.count i) : ℝ) := by
      refine (le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ j)))
      · calc
          S.fastLower / 2 = (S.fastLower / 2) * 1 := (mul_one _).symm
          _ ≤ (S.left.intercept j : ℝ) * (T.index p (Fin.castAdd S.right.count j) : ℝ) :=
            mul_le_mul hj_rate hj_ge_1 zero_le_one (by exact_mod_cast (hS.1 j).1)
      · exact mul_nonneg (by exact_mod_cast (hS.1 i).1) (Nat.cast_nonneg _)
    linarith
  · right
    unfold eventBeta mixedRightCost
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
    have hj_ge_1 : (1 : ℝ) ≤ (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hj_pos))
    have hj_rate : S.fastLower / 2 ≤ (S.right.intercept j : ℝ) := hS.2.2.2 j hj_fast
    have h_single : S.fastLower / 2 ≤
        ∑ i : Fin S.right.count,
          (S.right.intercept i : ℝ) * (T.index p (Fin.natAdd S.left.count i) : ℝ) := by
      refine (le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ j)))
      · calc
          S.fastLower / 2 = (S.fastLower / 2) * 1 := (mul_one _).symm
          _ ≤ (S.right.intercept j : ℝ) * (T.index p (Fin.natAdd S.left.count j) : ℝ) :=
            mul_le_mul hj_rate hj_ge_1 zero_le_one (by exact_mod_cast (hS.2.1 j).1)
      · exact mul_nonneg (by exact_mod_cast (hS.2.1 i).1) (Nat.cast_nonneg _)
    linarith

private theorem one_le_additiveFastDegree_event {S : MixedSpec} (T : OrderedMixedTree S)
    (p : Fin T.eventCount) :
    1 ≤ additiveFastDegree (T.index p) := by
  unfold additiveFastDegree
  rcases T.fast_event p with ⟨j, _, hj_pos⟩ | ⟨j, _, hj_pos⟩
  · exact (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hj_pos)).trans
      (Finset.single_le_sum (fun i _ => Nat.zero_le _)
        (Finset.mem_univ (Fin.castAdd S.right.count j)))
  · exact (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hj_pos)).trans
      (Finset.single_le_sum (fun i _ => Nat.zero_le _)
        (Finset.mem_univ (Fin.natAdd S.left.count j)))

private theorem eventCount_le_mass {S : MixedSpec} (T : OrderedMixedTree S) :
    T.eventCount ≤ T.mass := by
  unfold OrderedMixedTree.mass
  have h1 : T.eventCount ≤ ∑ parent : Fin T.eventCount, additiveFastDegree (T.index parent) := by
    calc
      T.eventCount = ∑ _ : Fin T.eventCount, 1 := by simp
      _ ≤ ∑ parent : Fin T.eventCount, additiveFastDegree (T.index parent) :=
        Finset.sum_le_sum fun p _ => one_le_additiveFastDegree_event T p
  omega

private theorem one_le_mass {S : MixedSpec} (T : OrderedMixedTree S) : 1 ≤ T.mass :=
  (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt T.event_positive)).trans (eventCount_le_mass T)

private theorem list_option_sum_nonneg {r : ℕ} (f : Option (Fin r) → ℚ)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∀ l : List (Option (Fin r)), 0 ≤ (l.map f).sum
  | [] => le_rfl
  | hd :: tl => by
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf0 hd) (list_option_sum_nonneg f hf0 tl)

private theorem list_option_sum_le_counts {r : ℕ} (f : Option (Fin r) → ℚ)
    (hf1 : ∀ x, f x ≤ 1) :
    ∀ l : List (Option (Fin r)),
      (l.map f).sum ≤ (l.count none : ℚ) + ∑ i : Fin r, (l.count (some i) : ℚ)
  | [] => by simp
  | none :: tl => by
      have ih := list_option_sum_le_counts f hf1 tl
      simp only [List.map_cons, List.sum_cons, List.count_cons_self, Nat.cast_add, Nat.cast_one]
      have h_some : (∑ i : Fin r, ((none :: tl).count (some i) : ℚ)) =
          ∑ i : Fin r, (tl.count (some i) : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [h_some]
      have hnone := hf1 none
      linarith
  | some i₀ :: tl => by
      have ih := list_option_sum_le_counts f hf1 tl
      simp only [List.map_cons, List.sum_cons]
      have h_none : (some i₀ :: tl).count none = tl.count none := by simp
      have h_some : (∑ i : Fin r, ((some i₀ :: tl).count (some i) : ℚ)) =
          (∑ i : Fin r, (tl.count (some i) : ℚ)) + 1 := by
        have h_term : ∀ i : Fin r,
            ((some i₀ :: tl).count (some i) : ℚ) =
              (tl.count (some i) : ℚ) + if i = i₀ then 1 else 0 := by
          intro i
          rw [List.count_cons]
          simp only [beq_iff_eq, Option.some.injEq]
          by_cases h : i = i₀
          · subst h; simp
          · have h' : i₀ ≠ i := Ne.symm h
            simp [h, h']
        simp only [h_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h_none, h_some]
      have hsome := hf1 (some i₀)
      linarith

private theorem homogeneousCost_nonneg {S : MixedSpec} (T : OrderedMixedTree S)
    (gap : Fin (T.eventCount + 1)) :
    0 ≤ (T.homogeneousCost gap : ℝ) := by
  unfold OrderedMixedTree.homogeneousCost
  have h1 : (0 : ℚ) ≤ if gap.val = T.eventCount then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℚ) ≤ ∑ parent : Fin T.eventCount,
      ((T.children parent).map (fun child => match child with
        | none => if gap.val ≤ parent.val then (1 : ℚ) else 0
        | some i => if i.val < gap.val ∧ gap.val ≤ parent.val then 1 else 0)).sum :=
    Finset.sum_nonneg fun parent _ =>
      list_option_sum_nonneg _ (fun x => by cases x <;> dsimp <;> split_ifs <;> norm_num)
        (T.children parent)
  exact_mod_cast add_nonneg h1 h2

private theorem homogeneousCost_le_two_mass {S : MixedSpec} (T : OrderedMixedTree S)
    (gap : Fin (T.eventCount + 1)) :
    (T.homogeneousCost gap : ℝ) ≤ 2 * (T.mass : ℝ) := by
  have h_rat : T.homogeneousCost gap ≤ 1 + (T.inputCount : ℚ) + (T.eventCount : ℚ) := by
    unfold OrderedMixedTree.homogeneousCost
    have h1 : (if gap.val = T.eventCount then (1 : ℚ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have h2 : (∑ parent : Fin T.eventCount,
        ((T.children parent).map (fun child => match child with
          | none => if gap.val ≤ parent.val then (1 : ℚ) else 0
          | some i => if i.val < gap.val ∧ gap.val ≤ parent.val then 1 else 0)).sum) ≤
        (T.inputCount : ℚ) + (T.eventCount : ℚ) := by
      calc
        (∑ parent : Fin T.eventCount,
            ((T.children parent).map (fun child => match child with
              | none => if gap.val ≤ parent.val then (1 : ℚ) else 0
              | some i => if i.val < gap.val ∧ gap.val ≤ parent.val then 1 else 0)).sum) ≤
          ∑ parent : Fin T.eventCount,
            (((T.children parent).count none : ℚ) +
              ∑ i : Fin T.eventCount, ((T.children parent).count (some i) : ℚ)) :=
          Finset.sum_le_sum fun parent _ =>
            list_option_sum_le_counts _ (fun x => by cases x <;> dsimp <;> split_ifs <;> norm_num)
              (T.children parent)
        _ = (∑ parent : Fin T.eventCount, ((T.children parent).count none : ℚ)) +
            ∑ i : Fin T.eventCount, ∑ parent : Fin T.eventCount,
              ((T.children parent).count (some i) : ℚ) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ ≤ (T.inputCount : ℚ) + (T.eventCount : ℚ) := by
          have h_in : (∑ parent : Fin T.eventCount, ((T.children parent).count none : ℚ)) =
              (T.inputCount : ℚ) := by
            unfold OrderedMixedTree.inputCount
            push_cast
            rfl
          have h_occ : (∑ i : Fin T.eventCount, ∑ parent : Fin T.eventCount,
              ((T.children parent).count (some i) : ℚ)) ≤ (T.eventCount : ℚ) := by
            calc
              (∑ i : Fin T.eventCount, ∑ parent : Fin T.eventCount,
                  ((T.children parent).count (some i) : ℚ)) =
                ∑ i : Fin T.eventCount,
                  (((∑ parent : Fin T.eventCount, (T.children parent).count (some i)) : ℕ) : ℚ) := by
                push_cast; rfl
              _ ≤ ∑ _ : Fin T.eventCount, (1 : ℚ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [T.occurrence i]
                split_ifs <;> norm_num
              _ = (T.eventCount : ℚ) := by simp
          linarith
    calc
      _ ≤ 1 + ((T.inputCount : ℚ) + (T.eventCount : ℚ)) := add_le_add h1 h2
      _ = 1 + (T.inputCount : ℚ) + (T.eventCount : ℚ) := by ring
  have h_real : (T.homogeneousCost gap : ℝ) ≤ 1 + (T.inputCount : ℝ) + (T.eventCount : ℝ) := by
    exact_mod_cast h_rat
  have h_mass_def : (T.inputCount : ℝ) + (T.eventCount : ℝ) ≤ (T.mass : ℝ) := by
    have : T.inputCount + T.eventCount ≤ T.mass := by
      unfold OrderedMixedTree.mass
      have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => one_le_additiveFastDegree_event T p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    exact_mod_cast this
  have h_mass_one : (1 : ℝ) ≤ (T.mass : ℝ) := by exact_mod_cast one_le_mass T
  linarith

private theorem mixedSmallSlope_pos (S : MixedSpec) : 0 < mixedSmallSlope S := by
  unfold mixedSmallSlope
  have hL : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  positivity

private theorem mixedSmallSlope_le (S : MixedSpec) : mixedSmallSlope S ≤ 1 / 64 := by
  unfold mixedSmallSlope
  have hL : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private theorem slope_mul_mixedSmallSlope_le_left (S : MixedSpec) (j : Fin S.left.count)
    (hj : 0 < S.left.intercept j) :
    64 * mixedSmallSlope S * |(S.left.slope j : ℝ)| ≤ (S.left.intercept j : ℝ) := by
  have hj_real : (0 : ℝ) < (S.left.intercept j : ℝ) := by exact_mod_cast hj
  have hj_pos_int : |smallPositiveIntercept (S.left.intercept j)| = (S.left.intercept j : ℝ) := by
    unfold smallPositiveIntercept
    have hnot : ¬(S.left.intercept j ≤ 0) := not_le.mpr hj
    simp only [hnot, ↓reduceIte, abs_of_pos hj_real]
  have hL_ge : |(S.left.slope j : ℝ)| / (S.left.intercept j : ℝ) ≤
      ∑ i, |(S.left.slope i : ℝ)| / |smallPositiveIntercept (S.left.intercept i)| := by
    rw [← hj_pos_int]
    exact Finset.single_le_sum
      (f := fun i : Fin S.left.count =>
        |(S.left.slope i : ℝ)| / |smallPositiveIntercept (S.left.intercept i)|)
      (fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  have hR_nonneg : 0 ≤ ∑ i, |(S.right.slope i : ℝ)| / |smallPositiveIntercept (S.right.intercept i)| :=
    Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  let D_den : ℝ := 1 +
    (∑ i, |(S.left.slope i : ℝ)| / |smallPositiveIntercept (S.left.intercept i)|) +
    ∑ i, |(S.right.slope i : ℝ)| / |smallPositiveIntercept (S.right.intercept i)|
  have hD_pos : 0 < D_den := by dsimp [D_den]; linarith [div_nonneg (abs_nonneg (S.left.slope j : ℝ)) hj_real.le]
  have h_le_D : |(S.left.slope j : ℝ)| / (S.left.intercept j : ℝ) ≤ D_den := by
    dsimp [D_den]; linarith
  have h_mul : |(S.left.slope j : ℝ)| ≤ D_den * (S.left.intercept j : ℝ) :=
    (div_le_iff₀ hj_real).mp h_le_D
  calc
    64 * mixedSmallSlope S * |(S.left.slope j : ℝ)| =
        (|(S.left.slope j : ℝ)| / D_den) := by
      change 64 * (1 / (64 * D_den)) * |(S.left.slope j : ℝ)| = |(S.left.slope j : ℝ)| / D_den
      have hD_ne : D_den ≠ 0 := hD_pos.ne'
      field_simp [hD_ne]
    _ ≤ (S.left.intercept j : ℝ) := (div_le_iff₀' hD_pos).mpr h_mul

private theorem slope_mul_mixedSmallSlope_le_right (S : MixedSpec) (j : Fin S.right.count)
    (hj : 0 < S.right.intercept j) :
    64 * mixedSmallSlope S * |(S.right.slope j : ℝ)| ≤ (S.right.intercept j : ℝ) := by
  have hj_real : (0 : ℝ) < (S.right.intercept j : ℝ) := by exact_mod_cast hj
  have hj_pos_int : |smallPositiveIntercept (S.right.intercept j)| = (S.right.intercept j : ℝ) := by
    unfold smallPositiveIntercept
    have hnot : ¬(S.right.intercept j ≤ 0) := not_le.mpr hj
    simp only [hnot, ↓reduceIte, abs_of_pos hj_real]
  have hR_ge : |(S.right.slope j : ℝ)| / (S.right.intercept j : ℝ) ≤
      ∑ i, |(S.right.slope i : ℝ)| / |smallPositiveIntercept (S.right.intercept i)| := by
    rw [← hj_pos_int]
    exact Finset.single_le_sum
      (f := fun i : Fin S.right.count =>
        |(S.right.slope i : ℝ)| / |smallPositiveIntercept (S.right.intercept i)|)
      (fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  have hL_nonneg : 0 ≤ ∑ i, |(S.left.slope i : ℝ)| / |smallPositiveIntercept (S.left.intercept i)| :=
    Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  let D_den : ℝ := 1 +
    (∑ i, |(S.left.slope i : ℝ)| / |smallPositiveIntercept (S.left.intercept i)|) +
    ∑ i, |(S.right.slope i : ℝ)| / |smallPositiveIntercept (S.right.intercept i)|
  have hD_pos : 0 < D_den := by dsimp [D_den]; linarith [div_nonneg (abs_nonneg (S.right.slope j : ℝ)) hj_real.le]
  have h_le_D : |(S.right.slope j : ℝ)| / (S.right.intercept j : ℝ) ≤ D_den := by
    dsimp [D_den]; linarith
  have h_mul : |(S.right.slope j : ℝ)| ≤ D_den * (S.right.intercept j : ℝ) :=
    (div_le_iff₀ hj_real).mp h_le_D
  calc
    64 * mixedSmallSlope S * |(S.right.slope j : ℝ)| =
        (|(S.right.slope j : ℝ)| / D_den) := by
      change 64 * (1 / (64 * D_den)) * |(S.right.slope j : ℝ)| = |(S.right.slope j : ℝ)| / D_den
      have hD_ne : D_den ≠ 0 := hD_pos.ne'
      field_simp [hD_ne]
    _ ≤ (S.right.intercept j : ℝ) := (div_le_iff₀' hD_pos).mpr h_mul

private theorem rateList_action_bound {S : MixedSpec} (R : MixedRateList)
    (hR : ∀ j, 0 ≤ R.intercept j ∧ (R.intercept j = 0 → 0 ≤ R.slope j))
    (hσ : ∀ j, 0 < R.intercept j → 64 * mixedSmallSlope S * |(R.slope j : ℝ)| ≤ (R.intercept j : ℝ))
    (j : Fin R.count) {M_z d_z w_re : ℝ} (hM : 0 ≤ M_z)
    (hw_low : -d_z ≤ w_re) (hw_abs : |w_re| ≤ 32 * mixedSmallSlope S * M_z + d_z) :
    (R.intercept j : ℝ) * M_z / 2 - |(R.slope j : ℝ)| * d_z ≤
      (R.intercept j : ℝ) * M_z + (R.slope j : ℝ) * w_re := by
  rcases eq_or_lt_of_le (hR j).1 with hj0 | hj_pos
  · have hj0_symm : R.intercept j = 0 := hj0.symm
    have hslope_nonneg : (0 : ℝ) ≤ (R.slope j : ℝ) := by exact_mod_cast (hR j).2 hj0_symm
    have habs_slope : |(R.slope j : ℝ)| = (R.slope j : ℝ) := abs_of_nonneg hslope_nonneg
    have h_mul : -(R.slope j : ℝ) * d_z ≤ (R.slope j : ℝ) * w_re := by nlinarith
    simp [hj0_symm, habs_slope]
    linarith
  · have h_abs_prod : |(R.slope j : ℝ) * w_re| ≤
        (R.intercept j : ℝ) * M_z / 2 + |(R.slope j : ℝ)| * d_z := by
      rw [abs_mul]
      calc
        |(R.slope j : ℝ)| * |w_re| ≤ |(R.slope j : ℝ)| * (32 * mixedSmallSlope S * M_z + d_z) :=
          mul_le_mul_of_nonneg_left hw_abs (abs_nonneg _)
        _ = (64 * mixedSmallSlope S * |(R.slope j : ℝ)|) * (M_z / 2) + |(R.slope j : ℝ)| * d_z := by
          ring
        _ ≤ (R.intercept j : ℝ) * (M_z / 2) + |(R.slope j : ℝ)| * d_z := by
          have := hσ j hj_pos
          have : 0 ≤ M_z / 2 := by positivity
          gcongr
        _ = (R.intercept j : ℝ) * M_z / 2 + |(R.slope j : ℝ)| * d_z := by ring
    have h_neg_abs : -|(R.slope j : ℝ) * w_re| ≤ (R.slope j : ℝ) * w_re := neg_abs_le _
    linarith

private theorem event_action_bound {S : MixedSpec} (hS : MixedSmallZeroRates S)
    (T : OrderedMixedTree S) (parent : Fin T.eventCount) (left_side : Bool)
    {M_z d_z w_re : ℝ} (hM : 0 ≤ M_z) (hd : 0 ≤ d_z)
    (hw_low : -d_z ≤ w_re) (hw_abs : |w_re| ≤ 32 * mixedSmallSlope S * M_z + d_z) :
    (if left_side then eventAlpha S T parent else eventBeta S T parent) * M_z -
      ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
        (additiveFastDegree (T.index parent) : ℝ) * d_z ≤
      ((if left_side then mixedLeftCost S false (T.index parent)
        else mixedRightCost S false (T.index parent) : ℚ) : ℝ) * M_z +
        ((if left_side then mixedLeftCost S true (T.index parent)
          else mixedRightCost S true (T.index parent) : ℚ) : ℝ) * w_re := by
  cases left_side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold eventBeta mixedRightCost
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
      Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    have h_sum_le :
        (∑ j : Fin S.right.count,
          ((S.right.intercept j : ℝ) * M_z / 2 - |(S.right.slope j : ℝ)| * d_z) *
            (T.index parent (Fin.natAdd S.left.count j) : ℝ)) ≤
        ∑ j : Fin S.right.count,
          ((S.right.intercept j : ℝ) * (T.index parent (Fin.natAdd S.left.count j) : ℝ) * M_z +
            (S.right.slope j : ℝ) * (T.index parent (Fin.natAdd S.left.count j) : ℝ) * w_re) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := rateList_action_bound S.right hS.2.1 (slope_mul_mixedSmallSlope_le_right S)
        j hM hw_low hw_abs
      have h_mul := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (T.index parent (Fin.natAdd S.left.count j)))
      linarith
    refine le_trans ?_ h_sum_le
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h_first :
        (∑ j : Fin S.right.count,
          (S.right.intercept j : ℝ) * (T.index parent (Fin.natAdd S.left.count j) : ℝ) / 2 * M_z) =
        ∑ j : Fin S.right.count,
          (S.right.intercept j : ℝ) * M_z / 2 * (T.index parent (Fin.natAdd S.left.count j) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h_first]
    have h_deg : ∀ j : Fin S.right.count,
        (T.index parent (Fin.natAdd S.left.count j) : ℝ) ≤ (additiveFastDegree (T.index parent) : ℝ) := by
      intro j
      unfold additiveFastDegree
      exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (T.index parent i))
        (Finset.mem_univ (Fin.natAdd S.left.count j))
    have h_second :
        (∑ j : Fin S.right.count,
          |(S.right.slope j : ℝ)| * d_z * (T.index parent (Fin.natAdd S.left.count j) : ℝ)) ≤
        ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
          (additiveFastDegree (T.index parent) : ℝ) * d_z := by
      calc
        (∑ j : Fin S.right.count,
            |(S.right.slope j : ℝ)| * d_z * (T.index parent (Fin.natAdd S.left.count j) : ℝ)) ≤
          ∑ j : Fin S.right.count,
            |(S.right.slope j : ℝ)| * d_z * (additiveFastDegree (T.index parent) : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (h_deg j) (mul_nonneg (abs_nonneg _) hd)
        _ = (∑ j : Fin S.right.count, |(S.right.slope j : ℝ)|) *
            (additiveFastDegree (T.index parent) : ℝ) * d_z := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
        _ ≤ ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
            (additiveFastDegree (T.index parent) : ℝ) * d_z := by
          have hL_nonneg : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| :=
            Finset.sum_nonneg fun j _ => abs_nonneg _
          have : 0 ≤ (additiveFastDegree (T.index parent) : ℝ) * d_z := mul_nonneg (Nat.cast_nonneg _) hd
          nlinarith
    linarith
  · simp only [↓reduceIte]
    unfold eventAlpha mixedLeftCost
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
      Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    have h_sum_le :
        (∑ j : Fin S.left.count,
          ((S.left.intercept j : ℝ) * M_z / 2 - |(S.left.slope j : ℝ)| * d_z) *
            (T.index parent (Fin.castAdd S.right.count j) : ℝ)) ≤
        ∑ j : Fin S.left.count,
          ((S.left.intercept j : ℝ) * (T.index parent (Fin.castAdd S.right.count j) : ℝ) * M_z +
            (S.left.slope j : ℝ) * (T.index parent (Fin.castAdd S.right.count j) : ℝ) * w_re) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := rateList_action_bound S.left hS.1 (slope_mul_mixedSmallSlope_le_left S)
        j hM hw_low hw_abs
      have h_mul := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (T.index parent (Fin.castAdd S.right.count j)))
      linarith
    refine le_trans ?_ h_sum_le
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h_first :
        (∑ j : Fin S.left.count,
          (S.left.intercept j : ℝ) * (T.index parent (Fin.castAdd S.right.count j) : ℝ) / 2 * M_z) =
        ∑ j : Fin S.left.count,
          (S.left.intercept j : ℝ) * M_z / 2 * (T.index parent (Fin.castAdd S.right.count j) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h_first]
    have h_deg : ∀ j : Fin S.left.count,
        (T.index parent (Fin.castAdd S.right.count j) : ℝ) ≤ (additiveFastDegree (T.index parent) : ℝ) := by
      intro j
      unfold additiveFastDegree
      exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (T.index parent i))
        (Finset.mem_univ (Fin.castAdd S.right.count j))
    have h_second :
        (∑ j : Fin S.left.count,
          |(S.left.slope j : ℝ)| * d_z * (T.index parent (Fin.castAdd S.right.count j) : ℝ)) ≤
        ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
          (additiveFastDegree (T.index parent) : ℝ) * d_z := by
      calc
        (∑ j : Fin S.left.count,
            |(S.left.slope j : ℝ)| * d_z * (T.index parent (Fin.castAdd S.right.count j) : ℝ)) ≤
          ∑ j : Fin S.left.count,
            |(S.left.slope j : ℝ)| * d_z * (additiveFastDegree (T.index parent) : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (h_deg j) (mul_nonneg (abs_nonneg _) hd)
        _ = (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)|) *
            (additiveFastDegree (T.index parent) : ℝ) * d_z := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
        _ ≤ ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
            (additiveFastDegree (T.index parent) : ℝ) * d_z := by
          have hR_nonneg : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| :=
            Finset.sum_nonneg fun j _ => abs_nonneg _
          have : 0 ≤ (additiveFastDegree (T.index parent) : ℝ) * d_z := mul_nonneg (Nat.cast_nonneg _) hd
          nlinarith
    linarith

private theorem gap_action_lower_bound {S : MixedSpec} (hS : MixedSmallZeroRates S)
    (T : OrderedMixedTree S) (gap : Fin (T.eventCount + 1))
    {M_z d_z w_re : ℝ} (hM : 0 ≤ M_z) (hd : 0 ≤ d_z)
    (hw_low : -d_z ≤ w_re) (hw_abs : |w_re| ≤ 32 * mixedSmallSlope S * M_z + d_z) :
    (∑ p : Fin T.eventCount, if gap.val ≤ p.val then eventAlpha S T p else eventBeta S T p) * M_z -
      2 * mixedMassSlopeConstant S * (T.mass : ℝ) * d_z ≤
      ((T.cost gap).1 : ℝ) * M_z + ((T.cost gap).2 : ℝ) * w_re := by
  have h_cast_sum : ∀ f : Fin T.eventCount → ℚ,
      ((∑ p : Fin T.eventCount, f p : ℚ) : ℝ) = ∑ p : Fin T.eventCount, (f p : ℝ) :=
    fun _ => by push_cast; rfl
  have h_cast_ite :
      (((if S.damped then T.homogeneousCost gap else 0 : ℚ) : ℝ)) =
        if S.damped then (T.homogeneousCost gap : ℝ) else 0 := by
    split_ifs <;> simp
  have h_rhs_eq :
      ((T.cost gap).1 : ℝ) * M_z + ((T.cost gap).2 : ℝ) * w_re =
        (∑ p : Fin T.eventCount,
          (((if gap.val ≤ p.val then mixedLeftCost S false (T.index p)
              else mixedRightCost S false (T.index p) : ℚ) : ℝ) * M_z +
            ((if gap.val ≤ p.val then mixedLeftCost S true (T.index p)
              else mixedRightCost S true (T.index p) : ℚ) : ℝ) * w_re)) +
          (if S.damped then (T.homogeneousCost gap : ℝ) else 0) * w_re := by
    dsimp [OrderedMixedTree.cost]
    rw [Rat.cast_add, h_cast_ite, h_cast_sum, h_cast_sum, add_mul, ← add_assoc,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [h_rhs_eq]
  have h_events :
      (∑ p : Fin T.eventCount, if gap.val ≤ p.val then eventAlpha S T p else eventBeta S T p) * M_z -
        ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
          (∑ p : Fin T.eventCount, (additiveFastDegree (T.index p) : ℝ)) * d_z ≤
      ∑ p : Fin T.eventCount,
        (((if gap.val ≤ p.val then mixedLeftCost S false (T.index p)
            else mixedRightCost S false (T.index p) : ℚ) : ℝ) * M_z +
          ((if gap.val ≤ p.val then mixedLeftCost S true (T.index p)
            else mixedRightCost S true (T.index p) : ℚ) : ℝ) * w_re) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    simpa [decide_eq_true_iff] using
      event_action_bound hS T p (decide (gap.val ≤ p.val)) hM hd hw_low hw_abs
  have h_homog :
      -(2 * (T.mass : ℝ) * d_z) ≤
        (if S.damped then (T.homogeneousCost gap : ℝ) else 0) * w_re := by
    split_ifs
    · have h_nonneg := homogeneousCost_nonneg T gap
      have h_le := homogeneousCost_le_two_mass T gap
      nlinarith
    · rw [zero_mul]
      have : 0 ≤ (T.mass : ℝ) := Nat.cast_nonneg _
      nlinarith
  have h_deg_le_mass :
      (∑ p : Fin T.eventCount, (additiveFastDegree (T.index p) : ℝ)) ≤ (T.mass : ℝ) := by
    unfold OrderedMixedTree.mass
    push_cast
    have : (0 : ℝ) ≤ (T.inputCount : ℝ) := Nat.cast_nonneg _
    linarith
  have h_slopes_nonneg :
      0 ≤ (∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h_slope_deg :
      ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
        (∑ p : Fin T.eventCount, (additiveFastDegree (T.index p) : ℝ)) * d_z ≤
      ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) *
        (T.mass : ℝ) * d_z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_deg_le_mass h_slopes_nonneg) hd
  unfold mixedMassSlopeConstant
  have h_comb :
      2 * (1 + ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|)) * (T.mass : ℝ) * d_z =
        2 * (T.mass : ℝ) * d_z +
          2 * (((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) * (T.mass : ℝ) * d_z) := by
    ring
  have h_pos_term :
      0 ≤ ((∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|) * (T.mass : ℝ) * d_z :=
    mul_nonneg (mul_nonneg h_slopes_nonneg (Nat.cast_nonneg _)) hd
  linarith

private theorem div_re_eq_mul_star_re_div_norm_sq (W L : ℂ) :
    (W / L).re = (W * (starRingEnd ℂ) L).re / ‖L‖ ^ 2 := by
  have h1 : W / L = (W * (starRingEnd ℂ) L) * (((‖L‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    div_eq_mul_inv]

private theorem weight_bound_on_outerBox {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) {x : MixedCoefficientPoint S} (hx : x ∈ mixedSmallOuterBox G) :
    ‖T.weight x‖ * (2 * (1 + 4 / S.fastLower)) ^ T.eventCount ≤ G.majorant T := by
  let x' : MixedCoefficientPoint S := ((2 : ℂ) • x.1, (2 : ℂ) • x.2.1, x.2.2.1, x.2.2.2)
  have hx' : x' ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(2 : ℂ) • x.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_ofNat]
      linarith
    · change ‖(2 : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_ofNat]
      linarith
    · change ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      linarith [G.input_positive]
    · change ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      linarith [G.parameter_positive]
  have h_maj := G.majorizes T x' hx'
  have h_fastLower_pos : 0 < S.fastLower := S.fastLower_positive
  have h_mon : ∀ p : Fin T.eventCount,
      2 * ‖mixedEventCoefficient S (T.index p) (T.children p).length x *
          fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖ ≤
        ‖mixedEventCoefficient S (T.index p) (T.children p).length x' *
          fastMonomial (Fin.append x'.1 x'.2.1) (T.index p)‖ := by
    intro p
    have h_coeff_eq :
        mixedEventCoefficient S (T.index p) (T.children p).length x' =
          mixedEventCoefficient S (T.index p) (T.children p).length x := rfl
    have h_amp_eq :
        Fin.append x'.1 x'.2.1 = (2 : ℂ) • Fin.append x.1 x.2.1 := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [x', Fin.append_left, Fin.append_right]
    have h_mon_scale :
        fastMonomial (Fin.append x'.1 x'.2.1) (T.index p) =
          (2 : ℂ) ^ additiveFastDegree (T.index p) *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
      rw [h_amp_eq]
      unfold fastMonomial additiveFastDegree
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    rw [h_coeff_eq, h_mon_scale, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h_deg : 1 ≤ additiveFastDegree (T.index p) := one_le_additiveFastDegree_event T p
    have h_pow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ additiveFastDegree (T.index p) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h_deg
    have h_nonneg : 0 ≤ ‖mixedEventCoefficient S (T.index p) (T.children p).length x‖ *
        ‖fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖ := by positivity
    nlinarith
  have h_prod_le :
      (2 : ℝ) ^ T.eventCount * ‖T.weight x‖ ≤ ‖T.weight x'‖ := by
    unfold OrderedMixedTree.weight
    have h_in_eq : x'.2.2.1 = x.2.2.1 := rfl
    rw [norm_mul, norm_mul, h_in_eq, norm_prod, norm_prod]
    have h_2pow : (2 : ℝ) ^ T.eventCount *
        (∏ p : Fin T.eventCount,
          ‖mixedEventCoefficient S (T.index p) (T.children p).length x *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖) =
        ∏ p : Fin T.eventCount,
          (2 * ‖mixedEventCoefficient S (T.index p) (T.children p).length x *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      (2 : ℝ) ^ T.eventCount *
          (‖x.2.2.1 ^ T.inputCount‖ *
            ∏ p : Fin T.eventCount,
              ‖mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖) =
        ‖x.2.2.1 ^ T.inputCount‖ *
          ((2 : ℝ) ^ T.eventCount *
            ∏ p : Fin T.eventCount,
              ‖mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖) := by ring
      _ = ‖x.2.2.1 ^ T.inputCount‖ *
          ∏ p : Fin T.eventCount,
            (2 * ‖mixedEventCoefficient S (T.index p) (T.children p).length x *
              fastMonomial (Fin.append x.1 x.2.1) (T.index p)‖) := by rw [h_2pow]
      _ ≤ ‖x.2.2.1 ^ T.inputCount‖ *
          ∏ p : Fin T.eventCount,
            ‖mixedEventCoefficient S (T.index p) (T.children p).length x' *
              fastMonomial (Fin.append x'.1 x'.2.1) (T.index p)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.prod_le_prod₀
          (fun p _ => mul_nonneg zero_le_two (norm_nonneg _))
          (fun p _ => h_mon p)
  calc
    ‖T.weight x‖ * (2 * (1 + 4 / S.fastLower)) ^ T.eventCount =
        ((2 : ℝ) ^ T.eventCount * ‖T.weight x‖) * (1 + 4 / S.fastLower) ^ T.eventCount := by
      rw [mul_pow]
      ring
    _ ≤ ‖T.weight x'‖ * (1 + 4 / S.fastLower) ^ T.eventCount := by
      refine mul_le_mul_of_nonneg_right h_prod_le ?_
      positivity
    _ ≤ G.majorant T := h_maj

set_option maxHeartbeats 800000 in
private theorem norm_tree_term_le {S : MixedSpec} (G : MixedTreeCoefficients S)
    (hS : MixedSmallZeroRates S) {threshold offset : ℝ}
    (hoff1 : 1 ≤ offset) (hoffK : 96 / S.fastLower ≤ offset)
    (hthr : 64 * offset + 68 ≤ threshold)
    {p : ℂ × ℂ} (hp : p ∈ mixedSmallClocks S (threshold / 2) (offset / 2) 17)
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedSmallOuterBox G)
    (T : OrderedMixedTree S) :
    ‖T.term p.1 p.2 x‖ ≤
      (G.majorant T / (T.eventCount.factorial : ℝ)) *
        Real.exp ((4352 * mixedMassSlopeConstant S / (S.fastLower * offset)) * (T.mass : ℝ)) := by
  let L : ℂ := p.1
  let W : ℂ := p.2
  obtain ⟨⟨hL_re_gt, hW_re_gt, hK_log, h_conj_re, h_mon_mid⟩, hW_norm_lt, hW_re_lt⟩ := hp
  have hfast_pos : 0 < S.fastLower := S.fastLower_positive
  let a' : ℝ := S.fastLower / 4
  have ha'_pos : 0 < a' := by dsimp [a']; positivity
  let K₀ : ℝ := 8 / S.fastLower
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hL_re_34 : 34 < L.re := by linarith
  have hW_re_34 : 34 < W.re := by linarith
  have hL_norm_ge_re : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hL_norm_34 : 34 < ‖L‖ := hL_re_34.trans_le hL_norm_ge_re
  have hL_norm_pos : 0 < ‖L‖ := by linarith
  have hL_ne_zero : L ≠ 0 := norm_pos_iff.mp hL_norm_pos
  have hlog_nonneg : 0 ≤ Real.log ‖L‖ := Real.log_nonneg (by linarith)
  let S₀ : ℝ := K₀ * Real.log ‖L‖
  have hS₀_nonneg : 0 ≤ S₀ := mul_nonneg hK₀_pos.le hlog_nonneg
  have h12K₀_le_off : 12 * K₀ ≤ offset := by
    have h96 : 12 * K₀ = 96 / S.fastLower := by dsimp [K₀]; ring
    linarith [hoffK]
  have h6S₀_le_Lre : 6 * S₀ ≤ L.re := by
    have h1 : 6 * S₀ ≤ 6 * K₀ * (Real.log ‖L‖ + 1) := by dsimp [S₀]; linarith
    have h2 : 6 * K₀ ≤ offset / 2 := by linarith
    have h3 : 6 * K₀ * (Real.log ‖L‖ + 1) ≤ (offset / 2) * (Real.log ‖L‖ + 1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [hK_log]
  have h2S₀_le_Lre : 2 * S₀ ≤ L.re := by linarith
  have hS₀_div_norm : S₀ / ‖L‖ ≤ 16 / (S.fastLower * offset) := by
    have h_off_pos : 0 < offset := by linarith
    have h_S₀_le : S₀ ≤ (2 * K₀ / offset) * ‖L‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_off_pos]
      have h1 : (offset / 2) * Real.log ‖L‖ ≤ L.re := by linarith [hK_log, h_off_pos]
      have h2 : (offset / 2) * Real.log ‖L‖ ≤ ‖L‖ := h1.trans hL_norm_ge_re
      have h3 : 2 * K₀ * ((offset / 2) * Real.log ‖L‖) ≤ 2 * K₀ * ‖L‖ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : S₀ * offset = 2 * K₀ * ((offset / 2) * Real.log ‖L‖) := by dsimp [S₀]; ring
      linarith
    have h_div : S₀ / ‖L‖ ≤ 2 * K₀ / offset := (div_le_iff₀ hL_norm_pos).mpr h_S₀_le
    have h_eq : 2 * K₀ / offset = 16 / (S.fastLower * offset) := by
      dsimp [K₀]
      ring
    linarith
  have hσ_le : mixedSmallSlope S ≤ 1 / 64 := mixedSmallSlope_le S
  have hW_le_L : ‖W‖ ≤ ‖L‖ := by
    have h1 : 17 * mixedSmallSlope S ≤ 1 := by linarith
    have h2 : (17 * mixedSmallSlope S) * ‖L‖ ≤ 1 * ‖L‖ :=
      mul_le_mul_of_nonneg_right h1 hL_norm_pos.le
    linarith [hW_norm_lt]
  have hWL_norm : ‖W / L‖ ≤ 17 * mixedSmallSlope S := by
    rw [norm_div, div_le_iff₀ hL_norm_pos]
    exact hW_norm_lt.le
  have hWL_re_low : -(34 / ‖L‖) ≤ (W / L).re := by
    rw [div_re_eq_mul_star_re_div_norm_sq, ← neg_div,
      div_le_div_iff₀ hL_norm_pos (sq_pos_of_pos hL_norm_pos)]
    have h1 : -17 * (‖L‖ + ‖W‖) ≤ (W * (starRingEnd ℂ) L).re := h_conj_re.le
    have h2 : -34 * ‖L‖ ≤ (W * (starRingEnd ℂ) L).re := by linarith
    have h3 : (-34 * ‖L‖) * ‖L‖ ≤ (W * (starRingEnd ℂ) L).re * ‖L‖ :=
      mul_le_mul_of_nonneg_right h2 hL_norm_pos.le
    linarith [show (-34 * ‖L‖) * ‖L‖ = -34 * ‖L‖ ^ 2 by ring]
  have hWL_re_abs : |(W / L).re| ≤ 32 * mixedSmallSlope S * 1 + 34 / ‖L‖ := by
    have h1 : |(W / L).re| ≤ ‖W / L‖ := Complex.abs_re_le_norm (W / L)
    have h2 : 0 ≤ 34 / ‖L‖ := by positivity
    have h3 : 0 ≤ mixedSmallSlope S := (mixedSmallSlope_pos S).le
    linarith
  let Z : ℂ := L - 2 * (S₀ : ℂ)
  have hZ_re : Z.re = L.re - 2 * S₀ := by dsimp [Z]; simp
  have hZ_re_nonneg : 0 ≤ Z.re := by rw [hZ_re]; linarith
  have hWZ_eq : (W / L) * Z = W - 2 * (S₀ : ℂ) * (W / L) := by
    dsimp [Z]
    field_simp [hL_ne_zero]
  have hWZ_re_eq : ((W / L) * Z).re = W.re - 2 * S₀ * (W / L).re := by
    rw [hWZ_eq]
    have : 2 * (S₀ : ℂ) * (W / L) = ((2 * S₀ : ℝ) : ℂ) * (W / L) := by push_cast; ring
    rw [this]
    simp [Complex.mul_re]
  have hWZ_re_nonneg : 0 ≤ ((W / L) * Z).re := by
    rw [hWZ_re_eq]
    have h_2S₀_WL : 2 * S₀ * ‖W / L‖ ≤ W.re := by
      rw [norm_div, ← mul_div_assoc, div_le_iff₀ hL_norm_pos]
      have h_4S₀ : 4 * S₀ ≤ (offset / 2) * (Real.log ‖L‖ + 1) := by
        have h1 : 4 * S₀ ≤ 4 * K₀ * (Real.log ‖L‖ + 1) := by dsimp [S₀]; linarith
        have h2 : 4 * K₀ ≤ offset / 2 := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have h_4S₀_le : 4 * S₀ * ‖W‖ ≤ (offset / 2) * (Real.log ‖L‖ + 1) * ‖W‖ :=
        mul_le_mul_of_nonneg_right h_4S₀ (norm_nonneg W)
      have h_rhs : ‖L‖ * W.re + 17 * (‖L‖ + ‖W‖) ≤ 2 * (W.re * ‖L‖) := by
        have h1 : 17 * (‖L‖ + ‖W‖) ≤ 34 * ‖L‖ := by linarith
        have h2 : 34 * ‖L‖ ≤ W.re * ‖L‖ :=
          mul_le_mul_of_nonneg_right hW_re_34.le hL_norm_pos.le
        linarith
      linarith [h_mon_mid]
    have h_re_le_norm : 2 * S₀ * (W / L).re ≤ 2 * S₀ * ‖W / L‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm (W / L)) (by positivity)
    linarith
  have hWZ_re_low : -(68 * S₀ / ‖L‖) ≤ ((W / L) * Z).re := by
    have : 0 ≤ 68 * S₀ / ‖L‖ := by positivity
    linarith
  have hWZ_re_abs : |((W / L) * Z).re| ≤
      32 * mixedSmallSlope S * Z.re + 68 * S₀ / ‖L‖ := by
    rw [abs_of_nonneg hWZ_re_nonneg, hWZ_re_eq, hZ_re]
    have h1 : -2 * S₀ * (W / L).re ≤ 68 * S₀ / ‖L‖ := by
      have h_mul := mul_le_mul_of_nonneg_left (neg_le_neg hWL_re_low) (by positivity : 0 ≤ 2 * S₀)
      have h_eq : 2 * S₀ * - -(34 / ‖L‖) = 68 * S₀ / ‖L‖ := by ring
      linarith
    have h2 : W.re ≤ 32 * mixedSmallSlope S * (L.re - 2 * S₀) := by
      have h_L_le : 17 * L.re ≤ 32 * (L.re - 2 * S₀) := by linarith
      have h_σ_pos : 0 ≤ mixedSmallSlope S := (mixedSmallSlope_pos S).le
      calc
        W.re ≤ 17 * mixedSmallSlope S * L.re := hW_re_lt.le
        _ = mixedSmallSlope S * (17 * L.re) := by ring
        _ ≤ mixedSmallSlope S * (32 * (L.re - 2 * S₀)) :=
          mul_le_mul_of_nonneg_left h_L_le h_σ_pos
        _ = 32 * mixedSmallSlope S * (L.re - 2 * S₀) := by ring
    linarith
  let c (g : Fin (T.eventCount + 1)) : ℂ :=
    ((T.cost g).1 : ℂ) + (W / L) * ((T.cost g).2 : ℂ)
  let δ₁ : ℝ := 2 * mixedMassSlopeConstant S * (T.mass : ℝ) * (34 / ‖L‖)
  let δ₂ : ℝ := 2 * mixedMassSlopeConstant S * (T.mass : ℝ) * (68 * S₀ / ‖L‖)
  have hc_re : ∀ g : Fin (T.eventCount + 1),
      -δ₁ + (∑ p_ev : Fin T.eventCount,
        if g.val ≤ p_ev.val then eventAlpha S T p_ev else eventBeta S T p_ev) ≤ (c g).re := by
    intro g
    have h_re_eq : (c g).re = ((T.cost g).1 : ℝ) * 1 + ((T.cost g).2 : ℝ) * (W / L).re := by
      dsimp [c]
      simp [Complex.mul_re]
      ring
    rw [h_re_eq]
    have h_act := gap_action_lower_bound hS T g zero_le_one (by positivity) hWL_re_low hWL_re_abs
    dsimp [δ₁]
    linarith
  have hc_mid : ∀ g : Fin (T.eventCount + 1), -δ₂ ≤ (c g * Z).re := by
    intro g
    have h_re_eq : (c g * Z).re =
        ((T.cost g).1 : ℝ) * Z.re + ((T.cost g).2 : ℝ) * ((W / L) * Z).re := by
      have : c g * Z = (((T.cost g).1 : ℝ) : ℂ) * Z + (((T.cost g).2 : ℝ) : ℂ) * ((W / L) * Z) := by
        dsimp [c]; ring
      rw [this]
      simp [Complex.mul_re]
    rw [h_re_eq]
    have h_act := gap_action_lower_bound hS T g hZ_re_nonneg (by positivity) hWZ_re_low hWZ_re_abs
    have h_sum_nonneg : 0 ≤ (∑ p_ev : Fin T.eventCount,
        if g.val ≤ p_ev.val then eventAlpha S T p_ev else eventBeta S T p_ev) * Z.re := by
      refine mul_nonneg (Finset.sum_nonneg fun p_ev _ => ?_) hZ_re_nonneg
      split_ifs
      · exact eventAlpha_nonneg hS T p_ev
      · exact eventBeta_nonneg hS T p_ev
    dsimp [δ₂]
    linarith
  have h_conv := conv_bound_three_seg ha'_pos hS₀_nonneg
    (eventAlpha S T) (eventBeta S T)
    (eventAlpha_nonneg hS T) (eventBeta_nonneg hS T) (event_fast_rate hS T)
    L c hc_re hc_mid
  have h_base_le :
      2 / a' + (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * Real.exp (-a' * S₀) ≤
        2 * (1 + 4 / S.fastLower) := by
    have h_2a' : 2 / a' = 8 / S.fastLower := by dsimp [a']; ring
    have h_a'S₀ : -a' * S₀ = -(Real.log ‖L‖ + Real.log ‖L‖) := by
      dsimp [a', S₀, K₀]
      have : S.fastLower ≠ 0 := hfast_pos.ne'
      field_simp [this]
      ring
    have h_exp_S₀ : Real.exp (-a' * S₀) = 1 / (‖L‖ * ‖L‖) := by
      rw [h_a'S₀, Real.exp_neg, Real.exp_add, Real.exp_log hL_norm_pos, one_div]
    have h_Z_norm : ‖L - 2 * (S₀ : ℂ)‖ ≤ ‖L‖ + 2 * S₀ := by
      have h1 := norm_sub_le L (2 * (S₀ : ℂ))
      have h2 : ‖(2 : ℂ) * (S₀ : ℂ)‖ = 2 * S₀ := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS₀_nonneg]
      linarith
    have h_sum_3L : 2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖ ≤ 3 * ‖L‖ := by linarith
    have h_rem_le_2 : (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * Real.exp (-a' * S₀) ≤ 2 := by
      rw [h_exp_S₀]
      calc
        (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * (1 / (‖L‖ * ‖L‖)) ≤
            (3 * ‖L‖) * (1 / (‖L‖ * ‖L‖)) :=
          mul_le_mul_of_nonneg_right h_sum_3L (by positivity)
        _ = 3 / ‖L‖ := by
          have : ‖L‖ ≠ 0 := hL_norm_pos.ne'
          field_simp [this]
        _ ≤ 2 := by
          rw [div_le_iff₀ hL_norm_pos]
          linarith
    have h_rhs_eq : 2 * (1 + 4 / S.fastLower) = 8 / S.fastLower + 2 := by ring
    linarith
  have h_exp_le :
      2 * δ₁ * S₀ + δ₂ ≤
        (4352 * mixedMassSlopeConstant S / (S.fastLower * offset)) * (T.mass : ℝ) := by
    have h_eq : 2 * δ₁ * S₀ + δ₂ =
        272 * mixedMassSlopeConstant S * (T.mass : ℝ) * (S₀ / ‖L‖) := by
      dsimp [δ₁, δ₂]
      ring
    rw [h_eq]
    have h_nonneg : 0 ≤ 272 * mixedMassSlopeConstant S * (T.mass : ℝ) := by
      unfold mixedMassSlopeConstant
      have h1 : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ (T.mass : ℝ) := Nat.cast_nonneg _
      positivity
    calc
      272 * mixedMassSlopeConstant S * (T.mass : ℝ) * (S₀ / ‖L‖) ≤
          272 * mixedMassSlopeConstant S * (T.mass : ℝ) * (16 / (S.fastLower * offset)) :=
        mul_le_mul_of_nonneg_left hS₀_div_norm h_nonneg
      _ = (4352 * mixedMassSlopeConstant S / (S.fastLower * offset)) * (T.mass : ℝ) := by ring
  have h_wt := weight_bound_on_outerBox G T hx
  unfold OrderedMixedTree.term
  rw [norm_mul]
  have h_base_nonneg : 0 ≤ 2 / a' + (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * Real.exp (-a' * S₀) := by
    positivity
  calc
    ‖T.weight x‖ * ‖exponentialConvolution (List.ofFn c) L‖ ≤
      ‖T.weight x‖ *
        (Real.exp (2 * δ₁ * S₀ + δ₂) *
          (2 / a' + (2 * S₀ + ‖L - 2 * (S₀ : ℂ)‖) * Real.exp (-a' * S₀)) ^ T.eventCount /
          (T.eventCount.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h_conv (norm_nonneg _)
    _ ≤ ‖T.weight x‖ *
        (Real.exp ((4352 * mixedMassSlopeConstant S / (S.fastLower * offset)) * (T.mass : ℝ)) *
          (2 * (1 + 4 / S.fastLower)) ^ T.eventCount /
          (T.eventCount.factorial : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul (Real.exp_le_exp.mpr h_exp_le)
        (pow_le_pow_left₀ h_base_nonneg h_base_le _)
        (pow_nonneg h_base_nonneg _) (Real.exp_nonneg _)
    _ = (‖T.weight x‖ * (2 * (1 + 4 / S.fastLower)) ^ T.eventCount) /
        (T.eventCount.factorial : ℝ) *
        Real.exp ((4352 * mixedMassSlopeConstant S / (S.fastLower * offset)) * (T.mass : ℝ)) := by
      ring
    _ ≤ (G.majorant T / (T.eventCount.factorial : ℝ)) *
        Real.exp ((4352 * mixedMassSlopeConstant S / (S.fastLower * offset)) * (T.mass : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact div_le_div_of_nonneg_right h_wt (Nat.cast_nonneg _)

/-! ### Section 4: Fiberwise mass summability -/

private theorem summable_majorant_mul_exp_mass {S : MixedSpec} (G : MixedTreeCoefficients S)
    {ε : ℝ} (_hε : 0 ≤ ε) (hratio : G.ratio * Real.exp ε < 1) :
    Summable (fun T : OrderedMixedTree S =>
      (G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (ε * (T.mass : ℝ))) := by
  let wNN (T : OrderedMixedTree S) : ℝ≥0 :=
    ⟨G.majorant T / (T.eventCount.factorial : ℝ),
      div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _)⟩
  let eNN : ℝ≥0 := ⟨Real.exp ε, Real.exp_nonneg ε⟩
  let rNN : ℝ≥0 := ⟨G.ratio, G.ratio_positive.le⟩
  let uNN (T : OrderedMixedTree S) : ℝ≥0 := wNN T * eNN ^ T.mass
  have hu_eq : (fun T : OrderedMixedTree S => (uNN T : ℝ)) =
      fun T => (G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (ε * (T.mass : ℝ)) := by
    funext T
    have hw : (wNN T : ℝ) = G.majorant T / (T.eventCount.factorial : ℝ) := rfl
    have he : (eNN : ℝ) = Real.exp ε := rfl
    change (wNN T : ℝ) * (eNN : ℝ) ^ T.mass = _
    rw [hw, he, ← Real.exp_nat_mul, mul_comm ε (T.mass : ℝ)]
  rw [← hu_eq]
  refine NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp ?_)
  have h_fiber_le : ∀ M : ℕ,
      (∑' T : OrderedMixedTree S,
        if T.mass = M then ((uNN T : ℝ≥0) : ℝ≥0∞) else 0) ≤
        (((rNN * eNN) ^ M : ℝ≥0) : ℝ≥0∞) := by
    intro M
    have h_term : ∀ T : OrderedMixedTree S,
        (if T.mass = M then ((uNN T : ℝ≥0) : ℝ≥0∞) else 0) =
          (if T.mass = M then ((wNN T : ℝ≥0) : ℝ≥0∞) else 0) * ((eNN ^ M : ℝ≥0) : ℝ≥0∞) := by
      intro T
      by_cases hM : T.mass = M
      · simp [hM, uNN, ENNReal.coe_mul]
      · simp [hM]
    simp_rw [h_term]
    rw [ENNReal.tsum_mul_right]
    let fM (T : OrderedMixedTree S) : ℝ :=
      if T.mass = M then G.majorant T / (T.eventCount.factorial : ℝ) else 0
    have hfM_nonneg : ∀ T, 0 ≤ fM T := fun T => by
      dsimp [fM]
      split_ifs
      · exact div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _)
      · exact le_rfl
    have hfM_le : ∀ T, fM T ≤ G.majorant T / (T.eventCount.factorial : ℝ) := fun T => by
      dsimp [fM]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _)
    have hfM_sum : Summable fM := G.summable.of_nonneg_of_le hfM_nonneg hfM_le
    let fM_NN (T : OrderedMixedTree S) : ℝ≥0 := ⟨fM T, hfM_nonneg T⟩
    have hfM_NN_sum : Summable fM_NN := NNReal.summable_coe.mp hfM_sum
    have h_ite_eq : (fun T : OrderedMixedTree S =>
        if T.mass = M then ((wNN T : ℝ≥0) : ℝ≥0∞) else 0) =
        fun T => ((fM_NN T : ℝ≥0) : ℝ≥0∞) := by
      funext T
      dsimp [fM_NN, fM, wNN]
      split_ifs <;> rfl
    rw [h_ite_eq, ← ENNReal.coe_tsum hfM_NN_sum, ← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.mpr ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    change (∑' T : OrderedMixedTree S, fM T) * (Real.exp ε) ^ M ≤ (G.ratio * Real.exp ε) ^ M
    have h_geom := G.geometric M
    change (∑' T : OrderedMixedTree S, fM T) ≤ G.ratio ^ M at h_geom
    calc
      (∑' T : OrderedMixedTree S, fM T) * (Real.exp ε) ^ M ≤
          G.ratio ^ M * (Real.exp ε) ^ M :=
        mul_le_mul_of_nonneg_right h_geom (by positivity)
      _ = (G.ratio * Real.exp ε) ^ M := (mul_pow _ _ _).symm
  have h_comm :
      (∑' T : OrderedMixedTree S, ((uNN T : ℝ≥0) : ℝ≥0∞)) =
        ∑' M : ℕ, ∑' T : OrderedMixedTree S,
          if T.mass = M then ((uNN T : ℝ≥0) : ℝ≥0∞) else 0 := by
    calc
      (∑' T : OrderedMixedTree S, ((uNN T : ℝ≥0) : ℝ≥0∞)) =
          ∑' T : OrderedMixedTree S, ∑' M : ℕ,
            if T.mass = M then ((uNN T : ℝ≥0) : ℝ≥0∞) else 0 := by
        congr 1
        funext T
        simp_rw [eq_comm (a := T.mass)]
        exact (tsum_ite_eq T.mass (fun _ : ℕ => ((uNN T : ℝ≥0) : ℝ≥0∞))).symm
      _ = _ := ENNReal.tsum_comm
  have h_geom_sum : Summable (fun M : ℕ => (rNN * eNN) ^ M) := by
    rw [← NNReal.summable_coe]
    change Summable (fun M : ℕ => ((rNN * eNN : ℝ≥0) : ℝ) ^ M)
    exact summable_geometric_of_lt_one (by positivity) hratio
  have h_total_le :
      (∑' T : OrderedMixedTree S, ((uNN T : ℝ≥0) : ℝ≥0∞)) ≤
        ∑' M : ℕ, (((rNN * eNN) ^ M : ℝ≥0) : ℝ≥0∞) := by
    rw [h_comm]
    exact ENNReal.summable.tsum_le_tsum h_fiber_le ENNReal.summable
  have h_rhs_lt_top : (∑' M : ℕ, (((rNN * eNN) ^ M : ℝ≥0) : ℝ≥0∞)) < ⊤ := by
    rw [← ENNReal.coe_tsum h_geom_sum]
    exact ENNReal.coe_lt_top
  exact (h_total_le.trans_lt h_rhs_lt_top).ne

/-! ### Section 5: Openness, uniform-limit analyticity, and `exists_mixedSmallPassage` -/

private theorem analyticOnNhd_tsum_of_summable_bound_local {E : Type*} {ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  let S_supp : Set ι := Function.support u
  have : Countable S_supp := hu.countable_support.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S_supp
  let g (n : ℕ) (x : E) : ℂ :=
    if h : ∃ j : S_supp, e j = n then f h.choose.1 x else 0
  let v (n : ℕ) : ℝ :=
    if h : ∃ j : S_supp, e j = n then |u h.choose.1| else 0
  have hg_ana : ∀ n : ℕ, AnalyticOnNhd ℂ (g n) U := by
    intro n
    dsimp [g]
    by_cases h : ∃ j : S_supp, e j = n
    · simp only [h, ↓reduceDIte]
      exact hf h.choose.1
    · simp only [h, ↓reduceDIte]
      exact analyticOnNhd_const
  have hg_bound : ∀ n : ℕ, ∀ x ∈ U, ‖g n x‖ ≤ v n := by
    intro n x hx
    dsimp [g, v]
    by_cases h : ∃ j : S_supp, e j = n
    · simp only [h, ↓reduceDIte]
      exact (hb h.choose.1 x hx).trans (le_abs_self _)
    · simp [h]
  have hv_comp : v ∘ e = fun j : S_supp => |u j.1| := by
    funext j
    have hj : ∃ j' : S_supp, e j' = e j := ⟨j, rfl⟩
    dsimp [v]
    simp only [hj, ↓reduceDIte, he hj.choose_spec]
  have hv_out : ∀ n ∉ Set.range e, v n = 0 := by
    intro n hn
    have hnot : ¬∃ j : S_supp, e j = n := hn
    dsimp [v]
    simp only [hnot, ↓reduceDIte]
  have hv_sum : Summable v := by
    rw [← he.summable_iff hv_out, hv_comp]
    exact hu.abs.subtype S_supp
  have h_tsum_eq : ∀ x ∈ U, (∑' n : ℕ, g n x) = ∑' i : ι, f i x := by
    intro x hx
    have hg_comp : ∀ j : S_supp, g (e j) x = f j.1 x := by
      intro j
      have hj : ∃ j' : S_supp, e j' = e j := ⟨j, rfl⟩
      dsimp [g]
      simp only [hj, ↓reduceDIte, he hj.choose_spec]
    have hg_out : ∀ n ∉ Set.range e, g n x = 0 := by
      intro n hn
      have hnot : ¬∃ j : S_supp, e j = n := hn
      dsimp [g]
      simp only [hnot, ↓reduceDIte]
    have hg_supp : Function.support (fun n : ℕ => g n x) ⊆ Set.range e :=
      Function.support_subset_iff'.mpr hg_out
    have h1 : (∑' n : ℕ, g n x) = ∑' j : S_supp, f j.1 x := by
      rw [← he.tsum_eq hg_supp]
      simp_rw [hg_comp]
    have h_supp_sub : Function.support (fun i : ι => f i x) ⊆ S_supp := by
      intro i hi
      rw [Function.mem_support] at hi ⊢
      intro hui
      have hle := hb i x hx
      rw [hui, norm_le_zero_iff] at hle
      exact hi hle
    rw [h1, tsum_subtype_eq_of_support_subset h_supp_sub]
  have h_unif : TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, g n x)
      (fun x => ∑' n : ℕ, g n x) Filter.atTop U :=
    tendstoUniformlyOn_tsum_nat hv_sum hg_bound
  let d : ℕ := Module.finrank ℂ E
  let equiv : E ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ E).equivFunL
  let U' : Set (Fin d → ℂ) := equiv.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage equiv.symm.continuous
  let F_part (N : ℕ) (y : Fin d → ℂ) : ℂ := ∑ n ∈ Finset.range N, g n (equiv.symm y)
  have hF_part_ana : ∀ N : ℕ, AnalyticOnNhd ℂ (F_part N) U' := by
    intro N
    refine Finset.analyticOnNhd_fun_sum (Finset.range N) fun n _ => ?_
    exact (hg_ana n).comp (equiv.symm.toContinuousLinearMap.analyticOnNhd U') (fun y hy => hy)
  have h_unif' : TendstoUniformlyOn F_part
      (fun y : Fin d → ℂ => ∑' n : ℕ, g n (equiv.symm y)) Filter.atTop U' :=
    h_unif.comp equiv.symm
  have h_lim_ana' : AnalyticOnNhd ℂ (fun y : Fin d → ℂ => ∑' n : ℕ, g n (equiv.symm y)) U' :=
    Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU' hF_part_ana h_unif'
  have h_lim_ana : AnalyticOnNhd ℂ (fun x : E => ∑' n : ℕ, g n x) U := by
    intro x hx
    have hxe : equiv x ∈ U' := by simpa [U'] using hx
    have hcomp := (h_lim_ana' (equiv x) hxe).comp (equiv.toContinuousLinearMap.analyticAt x)
    have heq : (fun z : E => ∑' n : ℕ, g n (equiv.symm (equiv z))) =
        fun z : E => ∑' n : ℕ, g n z := by
      funext z
      simp
    change AnalyticAt ℂ (fun z : E => ∑' n : ℕ, g n (equiv.symm (equiv z))) x at hcomp
    simpa [heq] using hcomp
  exact AnalyticOnNhd.congr hU h_lim_ana fun x hx => h_tsum_eq x hx

private theorem isOpen_mixedSmallClocks (S : MixedSpec) {T : ℝ} (hT : 0 ≤ T) (K δ : ℝ) :
    IsOpen (mixedSmallClocks S T K δ) := by
  let U₀ : Set (ℂ × ℂ) := {p | p.1 ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage continuous_fst
  have h_log_cont : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖) U₀ :=
    ContinuousOn.log (continuous_fst.norm.continuousOn) (fun p hp => norm_ne_zero_iff.mpr hp)
  let S₁ : Set (ℂ × ℂ) := {p | T < p.1.re}
  let S₂ : Set (ℂ × ℂ) := {p | T < p.2.re}
  let S₃ : Set (ℂ × ℂ) := {p | K * (Real.log ‖p.1‖ + 1) < p.1.re}
  let S₄ : Set (ℂ × ℂ) := {p | -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re}
  let S₅ : Set (ℂ × ℂ) := {p | K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ < ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}
  let S₆ : Set (ℂ × ℂ) := {p | ‖p.2‖ < δ * mixedSmallSlope S * ‖p.1‖}
  let S₇ : Set (ℂ × ℂ) := {p | p.2.re < δ * mixedSmallSlope S * p.1.re}
  have h_eq : mixedSmallClocks S T K δ =
      (U₀ ∩ S₃) ∩ (U₀ ∩ S₅) ∩ (S₁ ∩ S₂ ∩ S₄ ∩ S₆ ∩ S₇) := by
    ext p
    simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_inter_iff]
    dsimp [U₀, S₁, S₂, S₃, S₄, S₅, S₆, S₇]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
      have hp1 : p.1 ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at h1
        linarith
      exact ⟨⟨⟨hp1, h3⟩, ⟨hp1, h5⟩⟩, ⟨⟨⟨⟨h1, h2⟩, h4⟩, h6⟩, h7⟩⟩
    · rintro ⟨⟨⟨_, h3⟩, ⟨_, h5⟩⟩, ⟨⟨⟨⟨h1, h2⟩, h4⟩, h6⟩, h7⟩⟩
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
  rw [h_eq]
  have hU3 : IsOpen (U₀ ∩ S₃) := by
    have hc : ContinuousOn (fun p : ℂ × ℂ => p.1.re - K * (Real.log ‖p.1‖ + 1)) U₀ :=
      (Complex.continuous_re.comp continuous_fst).continuousOn.sub
        (continuousOn_const.mul (h_log_cont.add continuousOn_const))
    have heq3 : U₀ ∩ S₃ = U₀ ∩ (fun p : ℂ × ℂ => p.1.re - K * (Real.log ‖p.1‖ + 1)) ⁻¹' Set.Ioi 0 := by
      ext p; simp [S₃, sub_pos]
    rw [heq3]
    exact hc.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hU5 : IsOpen (U₀ ∩ S₅) := by
    have hc : ContinuousOn (fun p : ℂ × ℂ =>
        (‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) - K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) U₀ :=
      ((continuous_fst.norm.mul (Complex.continuous_re.comp continuous_snd)).add
        (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))).continuousOn.sub
        ((continuousOn_const.mul (h_log_cont.add continuousOn_const)).mul continuous_snd.norm.continuousOn)
    have heq5 : U₀ ∩ S₅ = U₀ ∩ (fun p : ℂ × ℂ =>
        (‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) - K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) ⁻¹' Set.Ioi 0 := by
      ext p; simp [S₅, sub_pos]
    rw [heq5]
    exact hc.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hS1 : IsOpen S₁ := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hS2 : IsOpen S₂ := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hS4 : IsOpen S₄ := isOpen_lt
    (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))
    (Complex.continuous_re.comp (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)))
  have hS6 : IsOpen S₆ := isOpen_lt continuous_snd.norm
    (continuous_const.mul continuous_fst.norm)
  have hS7 : IsOpen S₇ := isOpen_lt (Complex.continuous_re.comp continuous_snd)
    (continuous_const.mul (Complex.continuous_re.comp continuous_fst))
  exact (hU3.inter hU5).inter ((((hS1.inter hS2).inter hS4).inter hS6).inter hS7)

private theorem isOpen_mixedSmallOuterBox {S : MixedSpec} (G : MixedTreeCoefficients S) :
    IsOpen (mixedSmallOuterBox G) := by
  unfold mixedSmallOuterBox mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < 2 * G.amplitude} :=
    isOpen_lt continuous_fst.norm continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < 2 * G.amplitude} :=
    isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius} :=
    isOpen_lt (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
      continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * G.parameterRadius} :=
    isOpen_lt (((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private theorem analyticOnNhd_tree_term {S : MixedSpec} (G : MixedTreeCoefficients S)
    {T_thr K_off δ : ℝ} (hT : 0 ≤ T_thr) (T : OrderedMixedTree S) :
    AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => T.term q.1.1 q.1.2 q.2)
      (mixedSmallClocks S T_thr K_off δ ×ˢ mixedSmallOuterBox G) := by
  let U_dom := mixedSmallClocks S T_thr K_off δ ×ˢ mixedSmallOuterBox G
  let πL : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πx : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] MixedCoefficientPoint S :=
    ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)
  have hL_ne : ∀ q ∈ U_dom, πL q ≠ 0 := by
    intro q hq h0
    have hre := hq.1.1.1
    change T_thr < (πL q).re at hre
    rw [h0, Complex.zero_re] at hre
    linarith
  have hWL_ana : AnalyticOnNhd ℂ (fun q => πW q / πL q) U_dom :=
    (πW.analyticOnNhd U_dom).div (πL.analyticOnNhd U_dom) hL_ne
  have hc_vec_ana : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        fun g : Fin (T.eventCount + 1) =>
          ((T.cost g).1 : ℂ) + (πW q / πL q) * ((T.cost g).2 : ℂ)) U_dom := by
    have h_sum_eq :
        (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
          fun g : Fin (T.eventCount + 1) =>
            ((T.cost g).1 : ℂ) + (πW q / πL q) * ((T.cost g).2 : ℂ)) =
        fun q => ∑ g : Fin (T.eventCount + 1),
          ContinuousLinearMap.single ℂ (fun _ : Fin (T.eventCount + 1) => ℂ) g
            (((T.cost g).1 : ℂ) + (πW q / πL q) * ((T.cost g).2 : ℂ)) := by
      funext q g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h_sum_eq]
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun g _ => ?_
    exact (ContinuousLinearMap.single ℂ (fun _ : Fin (T.eventCount + 1) => ℂ) g).comp_analyticOnNhd
      (analyticOnNhd_const.add (hWL_ana.mul analyticOnNhd_const))
  have hconv_ana : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        exponentialConvolution
          (List.ofFn (fun g => ((T.cost g).1 : ℂ) + (q.1.2 / q.1.1) * ((T.cost g).2 : ℂ)))
          q.1.1) U_dom :=
    (analyticOnNhd_exponentialConvolution_ofFn T.eventCount).comp
      (hc_vec_ana.prod (πL.analyticOnNhd U_dom)) (fun _ _ => Set.mem_univ _)
  have hx_maps : Set.MapsTo πx U_dom
      (mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius)) := by
    intro q hq
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hq.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖q.2.1‖ < 4 * G.amplitude
      linarith [G.amplitude_positive]
    · change ‖q.2.2.1‖ < 4 * G.amplitude
      linarith [G.amplitude_positive]
    · change ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      linarith [G.input_positive]
    · change ‖q.2.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      linarith [G.parameter_positive]
  have hwt_ana : AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => T.weight q.2) U_dom :=
    (G.analytic T).comp (πx.analyticOnNhd U_dom) hx_maps
  exact hwt_ana.mul hconv_ana

end SmallPassageHelpers

/-- The tree series of the small-slope passage converges to a holomorphic bounded function on the small-slope clocks.
Source: `08-mixed.tex:209–325` (`lem:mixed-actual`, Lemma mixed-tree). -/
theorem exists_mixedSmallPassage (G : MixedTreeCoefficients S) (hS : MixedSmallZeroRates S) :
    Nonempty (MixedSmallPassage G) := by
  have hfast_pos : 0 < S.fastLower := S.fastLower_positive
  have hlog_neg : Real.log G.ratio < 0 := Real.log_neg G.ratio_positive G.ratio_small
  let ε₀ : ℝ := -Real.log G.ratio / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hslope_const_nonneg : 0 ≤ mixedMassSlopeConstant S := by
    unfold mixedMassSlopeConstant
    have h1 : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  let offset : ℝ := max 1 (max (96 / S.fastLower)
    (4352 * mixedMassSlopeConstant S / (S.fastLower * ε₀)))
  let threshold : ℝ := 64 * offset + 68
  have hoff1 : 1 ≤ offset := le_max_left _ _
  have hoff_pos : 0 < offset := zero_lt_one.trans_le hoff1
  have hoffK : 96 / S.fastLower ≤ offset :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hoff_eps : 4352 * mixedMassSlopeConstant S / (S.fastLower * ε₀) ≤ offset :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hthr : 64 * offset + 68 ≤ threshold := le_rfl
  have hthr_div_nonneg : 0 ≤ threshold / 2 := by dsimp [threshold]; linarith
  let ε : ℝ := 4352 * mixedMassSlopeConstant S / (S.fastLower * offset)
  have hε_nonneg : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ ε₀ := by
    dsimp [ε]
    rw [div_le_iff₀ (mul_pos hfast_pos hoff_pos)]
    have h_mul := (div_le_iff₀ (mul_pos hfast_pos hε₀_pos)).mp hoff_eps
    linarith
  have hratio_exp : G.ratio * Real.exp ε < 1 := by
    have h1 : G.ratio * Real.exp ε ≤ G.ratio * Real.exp ε₀ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hε_le) G.ratio_positive.le
    have h2 : G.ratio * Real.exp ε₀ = Real.exp (Real.log G.ratio / 2) := by
      conv_lhs => rw [← Real.exp_log G.ratio_positive]
      dsimp [ε₀]
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (Real.log G.ratio / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let u (T : OrderedMixedTree S) : ℝ :=
    (G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (ε * (T.mass : ℝ))
  have hu_sum : Summable u := summable_majorant_mul_exp_mass G hε_nonneg hratio_exp
  let U_dom : Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    mixedSmallClocks S (threshold / 2) (offset / 2) 17 ×ˢ mixedSmallOuterBox G
  have hU_open : IsOpen U_dom :=
    (isOpen_mixedSmallClocks S hthr_div_nonneg (offset / 2) 17).prod (isOpen_mixedSmallOuterBox G)
  have h_term_bound : ∀ (T : OrderedMixedTree S), ∀ q ∈ U_dom,
      ‖T.term q.1.1 q.1.2 q.2‖ ≤ u T :=
    fun T q hq => norm_tree_term_le G hS hoff1 hoffK hthr hq.1 hq.2 T
  have h_summable : ∀ q ∈ U_dom,
      Summable (fun T : OrderedMixedTree S => T.term q.1.1 q.1.2 q.2) :=
    fun q hq => hu_sum.of_norm_bounded (fun T => h_term_bound T q hq)
  have h_tsum_ana : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        ∑' T : OrderedMixedTree S, T.term q.1.1 q.1.2 q.2) U_dom :=
    analyticOnNhd_tsum_of_summable_bound_local hU_open
      (fun T => analyticOnNhd_tree_term G hthr_div_nonneg T) hu_sum h_term_bound
  let πW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πz : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) _).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S))))
  have h_free_ana : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => mixedFreeOutput S q.1.2 q.2) U_dom := by
    unfold mixedFreeOutput
    by_cases hd : S.damped = true
    · simp only [hd, ↓reduceIte]
      exact ((πW.analyticOnNhd U_dom).neg.cexp).mul (πz.analyticOnNhd U_dom)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact πz.analyticOnNhd U_dom
  have h_out_ana : AnalyticOnNhd ℂ (Function.uncurry (mixedSmallTreeOutput G)) U_dom := by
    have heq : Function.uncurry (mixedSmallTreeOutput G) =
        fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
          mixedFreeOutput S q.1.2 q.2 + ∑' T : OrderedMixedTree S, T.term q.1.1 q.1.2 q.2 := by
      funext q
      rfl
    rw [heq]
    exact h_free_ana.add h_tsum_ana
  let outputBound : ℝ :=
    (2 * G.inputRadius + ‖(S.stateCenter : ℂ)‖) + ∑' T : OrderedMixedTree S, u T
  have h_out_bound : ∀ p ∈ mixedSmallClocks S (threshold / 2) (offset / 2) 17,
      ∀ x ∈ mixedSmallOuterBox G, ‖mixedSmallTreeOutput G p x‖ ≤ outputBound := by
    intro p hp x hx
    unfold mixedSmallTreeOutput
    have h_z_bound : ‖x.2.2.1‖ ≤ 2 * G.inputRadius + ‖(S.stateCenter : ℂ)‖ := by
      have htri := norm_add_le (x.2.2.1 - (S.stateCenter : ℂ)) (S.stateCenter : ℂ)
      rw [sub_add_cancel] at htri
      linarith [hx.2.2.1]
    have h_free_le : ‖mixedFreeOutput S p.2 x‖ ≤ 2 * G.inputRadius + ‖(S.stateCenter : ℂ)‖ := by
      unfold mixedFreeOutput
      by_cases hd : S.damped = true
      · simp only [hd, ↓reduceIte, norm_mul, Complex.norm_exp, Complex.neg_re]
        have hW_pos : 0 ≤ p.2.re := hthr_div_nonneg.trans hp.1.2.1.le
        have hexp_le : Real.exp (-p.2.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc
          Real.exp (-p.2.re) * ‖x.2.2.1‖ ≤ 1 * ‖x.2.2.1‖ :=
            mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
          _ ≤ 2 * G.inputRadius + ‖(S.stateCenter : ℂ)‖ := by linarith
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact h_z_bound
    have h_tsum_le : ‖∑' T : OrderedMixedTree S, T.term p.1 p.2 x‖ ≤ ∑' T : OrderedMixedTree S, u T :=
      norm_tsum_le_tsum_norm (h_summable (p, x) ⟨hp, hx⟩).norm |>.trans
        (Summable.tsum_le_tsum (fun T => h_term_bound T (p, x) ⟨hp, hx⟩)
          (h_summable (p, x) ⟨hp, hx⟩).norm hu_sum)
    exact (norm_add_le _ _).trans (add_le_add h_free_le h_tsum_le)
  exact ⟨{
    threshold := threshold
    offset := offset
    offset_large := hoff1
    threshold_large := hthr
    summable := h_summable
    analytic := h_out_ana
    outputBound := outputBound
    output_bounded := h_out_bound
  }⟩

end Hilbert16.MixedLayers
