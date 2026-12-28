import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallSlotForm
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Flag evaluations of the small-damping small arguments

The flag evaluations of the slow exponential `D = e^{-ωW}`, of the charge argument `Z_lead^P e^{-νL} D^{-σ}`, of the
clock blocks `a_L (1 + θ_L) = L / Z_{lead L}` and `(a_W (1 + θ_W))⁻¹ = Z_{lead W} / W`, of the inverse leading slots and of
the inverse ratio `h = W / L` are the corresponding formal arrays of the flag substitution; an analytic function of the
coefficient point evaluates to the germ of its value at the bounded arguments.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
variable {E : FlagChartExtension D}

private theorem smallFlag_const_congr {f₁ f₂ : Space n → ℂ}
    (h : f₁ =ᶠ[nhds b] f₂) :
    flagConstant (b := b) m f₁ = flagConstant (b := b) m f₂ := by
  unfold flagConstant ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ f₁ b
  · have h₂ : AnalyticAt ℝ f₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact congrArg (Hilbert16.Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b))
      ((ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h)
  · have h₂ : ¬ AnalyticAt ℝ f₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem smallFlag_const_zero : flagConstant (b := b) m (fun _ => (0 : ℂ)) = 0 := by
  unfold flagConstant ordinaryGermAt
  rw [dif_pos analyticAt_const]
  exact map_zero (Hilbert16.Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b))

private theorem smallFlag_germ_mul {f g : Space n → ℂ}
    (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g b) :
    ordinaryGermAt b (fun t => f t * g t) = ordinaryGermAt b f * ordinaryGermAt b g := by
  unfold ordinaryGermAt
  have hfg : AnalyticAt ℝ (fun t => f t * g t) b := hf.mul hg
  rw [dif_pos hf, dif_pos hg, dif_pos hfg]
  rfl

private theorem smallFlag_const_mul {f g : Space n → ℂ}
    (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g b) :
    flagConstant (b := b) m (fun t => f t * g t) =
      flagConstant m f * flagConstant m g := by
  unfold flagConstant
  rw [smallFlag_germ_mul hf hg, map_mul]

private theorem smallFlag_const_one : flagConstant (b := b) m (fun _ => (1 : ℂ)) = 1 := by
  unfold flagConstant ordinaryGermAt
  rw [dif_pos analyticAt_const]
  exact map_one _

private theorem smallFlag_analyticAt_exp {h : Space n → ℝ} (hh : AnalyticAt ℝ h b) :
    AnalyticAt ℝ (fun t => ((Real.exp (h t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hh.rexp

private theorem smallFlag_const_exp_add {f g : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g b) :
    flagConstant (b := b) m (fun t => ((Real.exp (f t + g t) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (f t) : ℝ) : ℂ)) *
        flagConstant m (fun t => ((Real.exp (g t) : ℝ) : ℂ)) := by
  have heq : (fun t : Space n => ((Real.exp (f t + g t) : ℝ) : ℂ)) =
      fun t => ((Real.exp (f t) : ℝ) : ℂ) * ((Real.exp (g t) : ℝ) : ℂ) := by
    funext t
    simp only [Real.exp_add, Complex.ofReal_mul]
  calc
    flagConstant (b := b) m (fun t => ((Real.exp (f t + g t) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (f t) : ℝ) : ℂ) *
        ((Real.exp (g t) : ℝ) : ℂ)) := by
          exact smallFlag_const_congr (Filter.Eventually.of_forall fun t => congrFun heq t)
    _ = _ := smallFlag_const_mul (smallFlag_analyticAt_exp hf) (smallFlag_analyticAt_exp hg)

private theorem smallFlag_const_exp_inverse {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) :
    Ring.inverse (flagConstant (b := b) m (fun t => ((Real.exp (f t) : ℝ) : ℂ))) =
      flagConstant m (fun t => ((Real.exp (-f t) : ℝ) : ℂ)) := by
  have hmul : flagConstant (b := b) m (fun t => ((Real.exp (f t) : ℝ) : ℂ)) *
      flagConstant m (fun t => ((Real.exp (-f t) : ℝ) : ℂ)) = 1 := by
    calc
      flagConstant (b := b) m (fun t => ((Real.exp (f t) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (-f t) : ℝ) : ℂ)) =
        flagConstant m (fun t => ((Real.exp (f t + -f t) : ℝ) : ℂ)) :=
          (smallFlag_const_exp_add hf hf.neg).symm
      _ = flagConstant m (fun _ => (1 : ℂ)) := by
        apply smallFlag_const_congr
        exact Filter.Eventually.of_forall fun t => by simp
      _ = 1 := smallFlag_const_one
  have hu : IsUnit (flagConstant (b := b) m (fun t => ((Real.exp (f t) : ℝ) : ℂ))) :=
    IsUnit.of_mul_eq_one _ hmul
  calc
    Ring.inverse (flagConstant (b := b) m (fun t => ((Real.exp (f t) : ℝ) : ℂ))) =
      Ring.inverse (flagConstant m (fun t => ((Real.exp (f t) : ℝ) : ℂ))) *
        (flagConstant m (fun t => ((Real.exp (f t) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (-f t) : ℝ) : ℂ))) := by rw [hmul, mul_one]
    _ = (Ring.inverse (flagConstant m (fun t => ((Real.exp (f t) : ℝ) : ℂ))) *
          flagConstant m (fun t => ((Real.exp (f t) : ℝ) : ℂ))) *
        flagConstant m (fun t => ((Real.exp (-f t) : ℝ) : ℂ)) := by ring
    _ = flagConstant m (fun t => ((Real.exp (-f t) : ℝ) : ℂ)) := by
      rw [Ring.inverse_mul_cancel _ hu, one_mul]

private theorem smallFlag_exp_add (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail x + Fin.tail y)) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [ih]
    rfl

private theorem smallFlag_monomial_mul (x y : Space m) :
    flagMonomial (b := b) m x * flagMonomial m y = flagMonomial m (x + y) := by
  unfold flagMonomial
  rw [smallFlag_exp_add, Hilbert16.Retest.CoefficientArray.monomial_mul]

private theorem smallFlag_monomial_zero : flagMonomial (b := b) m (0 : Space m) = 1 := by
  unfold flagMonomial
  rw [exponentOfCoordinates_zero, Hilbert16.Retest.CoefficientArray.monomial_zero]

private theorem smallFlag_sa_const (P : FlagPresentation E) (c : ℂ) :
    P.SmallAnalytic (fun _ => c) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun _ _ => analyticAt_const⟩

private theorem smallFlag_sa_coord (P : FlagPresentation E) (t : Fin P.count) :
    P.SmallAnalytic (fun y => y.1 t) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _,
    fun _ _ => analyticAt_pi_iff.mp analyticAt_fst t⟩

private theorem smallFlag_sa_ordinary (P : FlagPresentation E) (f : ComplexSpace n → ℂ)
    {V : Set (ComplexSpace n)} (hV : IsOpen V) (hb : complexify b ∈ V)
    (hf : AnalyticOnNhd ℂ f V) : P.SmallAnalytic (fun y => f y.2) :=
  ⟨1, V, one_pos, hV, hb, fun y hy => (hf y.2 hy.2).comp analyticAt_snd⟩

private theorem smallFlag_sa_join (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    ∃ ρ V, 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V) := by
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hb₁, hf'⟩ := hf
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hb₂, hg'⟩ := hg
  refine ⟨min ρ₁ ρ₂, V₁ ∩ V₂, lt_min hρ₁ hρ₂, hV₁.inter hV₂, ⟨hb₁, hb₂⟩, ?_, ?_⟩
  · exact hf'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Set.inter_subset_left)
  · exact hg'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.inter_subset_right)

private theorem smallFlag_sa_add (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y + g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := smallFlag_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).add (hg' y hy)⟩

private theorem smallFlag_sa_mul (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y * g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := smallFlag_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).mul (hg' y hy)⟩

private theorem smallFlag_sa_sum (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.SmallAnalytic (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smallFlag_sa_const P 0
  | insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [heq]
    exact smallFlag_sa_add P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem smallFlag_eval_const (P : FlagPresentation E) (c : ℂ) :
    P.flagEvaluation (fun _ => c) = flagConstant m (fun _ => c) :=
  P.flagEvaluation_ordinary (h := fun _ => c) (V := Set.univ) isOpen_univ (Set.mem_univ _)
    analyticOnNhd_const

private theorem smallFlag_eval_sum (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.flagEvaluation (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, P.flagEvaluation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change P.flagEvaluation (fun _ => (0 : ℂ)) = 0
    rw [P.flagEvaluation_ordinary (h := fun _ => (0 : ℂ)) (V := Set.univ)
      isOpen_univ (Set.mem_univ _) analyticOnNhd_const]
    exact smallFlag_const_zero
  | insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [heq, P.flagEvaluation_add (hf a (Finset.mem_insert_self a s))
      (smallFlag_sa_sum P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem smallFlag_eval_mul_const (P : FlagPresentation E) (c : ℂ)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f) :
    P.flagEvaluation (fun y => c * f y) = flagConstant m (fun _ => c) * P.flagEvaluation f := by
  rw [← smallFlag_eval_const P c]
  exact P.flagEvaluation_mul (smallFlag_sa_const P c) hf

private theorem smallFlag_formalScale_inverse (i : Fin m) :
    flagMonomial (b := b) m (F.coefficient i) *
        flagConstant m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) =
      Ring.inverse (formalScale D i) := by
  let hbg : Space n → ℝ := fun t => D.background t i
  have hbgA : AnalyticAt ℝ hbg b := analyticAt_pi_iff.mp
    (D.background_analytic b D.ordinary_contains) i
  have hpos : AnalyticAt ℝ (fun t => ((Real.exp (hbg t) : ℝ) : ℂ)) b :=
    smallFlag_analyticAt_exp hbgA
  have hneg : AnalyticAt ℝ (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ)) b :=
    smallFlag_analyticAt_exp hbgA.neg
  have hconst : flagConstant (b := b) m
      (fun t => ((Real.exp (hbg t) : ℝ) : ℂ) * ((Real.exp (-hbg t) : ℝ) : ℂ)) = 1 := by
    have heq : (fun t : Space n =>
        ((Real.exp (hbg t) : ℝ) : ℂ) * ((Real.exp (-hbg t) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      funext t
      exact_mod_cast (show Real.exp (hbg t) * Real.exp (-hbg t) = 1 by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [heq]
    unfold flagConstant ordinaryGermAt
    rw [dif_pos analyticAt_const]
    exact map_one _
  have hmon : flagMonomial (b := b) m (-(F.coefficient i)) *
      flagMonomial m (F.coefficient i) = 1 := by
    rw [smallFlag_monomial_mul, neg_add_cancel, smallFlag_monomial_zero]
  have hmul : formalScale D i *
      (flagMonomial (b := b) m (F.coefficient i) *
        flagConstant m (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ))) = 1 := by
    unfold formalScale
    calc
      (flagMonomial (b := b) m (-(F.coefficient i)) *
          flagConstant m (fun t => ((Real.exp (hbg t) : ℝ) : ℂ))) *
          (flagMonomial m (F.coefficient i) *
            flagConstant m (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ))) =
        (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial m (F.coefficient i)) *
          (flagConstant m (fun t => ((Real.exp (hbg t) : ℝ) : ℂ)) *
            flagConstant m (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ))) := by ring
      _ = (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial m (F.coefficient i)) *
          flagConstant m (fun t => ((Real.exp (hbg t) : ℝ) : ℂ) *
            ((Real.exp (-hbg t) : ℝ) : ℂ)) := by rw [smallFlag_const_mul hpos hneg]
      _ = 1 := by rw [hmon, hconst, one_mul]
  have hu : IsUnit (formalScale D i) := IsUnit.of_mul_eq_one _ hmul
  calc
    flagMonomial (b := b) m (F.coefficient i) *
        flagConstant m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) =
      Ring.inverse (formalScale D i) * formalScale D i *
        (flagMonomial m (F.coefficient i) *
          flagConstant m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) := by
            rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (formalScale D i) := by
      rw [mul_assoc, hmul, mul_one]

private theorem smallFlag_formalScale_mul_raw (i : Fin m) :
    formalScale D i *
      (flagMonomial (b := b) m (F.coefficient i) *
        flagConstant m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) = 1 := by
  let hbg : Space n → ℝ := fun t => D.background t i
  have hbgA : AnalyticAt ℝ hbg b := analyticAt_pi_iff.mp
    (D.background_analytic b D.ordinary_contains) i
  have hpos : AnalyticAt ℝ (fun t => ((Real.exp (hbg t) : ℝ) : ℂ)) b :=
    smallFlag_analyticAt_exp hbgA
  have hneg : AnalyticAt ℝ (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ)) b :=
    smallFlag_analyticAt_exp hbgA.neg
  have hconst : flagConstant (b := b) m
      (fun t => ((Real.exp (hbg t) : ℝ) : ℂ) * ((Real.exp (-hbg t) : ℝ) : ℂ)) = 1 := by
    have heq : (fun t : Space n =>
        ((Real.exp (hbg t) : ℝ) : ℂ) * ((Real.exp (-hbg t) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      funext t
      exact_mod_cast (show Real.exp (hbg t) * Real.exp (-hbg t) = 1 by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [heq]
    unfold flagConstant ordinaryGermAt
    rw [dif_pos analyticAt_const]
    exact map_one _
  have hmon : flagMonomial (b := b) m (-(F.coefficient i)) *
      flagMonomial m (F.coefficient i) = 1 := by
    rw [smallFlag_monomial_mul, neg_add_cancel, smallFlag_monomial_zero]
  unfold formalScale
  calc
    (flagMonomial (b := b) m (-(F.coefficient i)) *
        flagConstant m (fun t => ((Real.exp (hbg t) : ℝ) : ℂ))) *
        (flagMonomial m (F.coefficient i) *
          flagConstant m (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ))) =
      (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial m (F.coefficient i)) *
        (flagConstant m (fun t => ((Real.exp (hbg t) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (-hbg t) : ℝ) : ℂ))) := by ring
    _ = (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial m (F.coefficient i)) *
        flagConstant m (fun t => ((Real.exp (hbg t) : ℝ) : ℂ) *
          ((Real.exp (-hbg t) : ℝ) : ℂ)) := by rw [smallFlag_const_mul hpos hneg]
    _ = 1 := by rw [hmon, hconst, one_mul]

private theorem smallFlag_formalScale_unit (i : Fin m) : IsUnit (formalScale D i) := by
  have hmul := smallFlag_formalScale_mul_raw (D := D) i
  rw [smallFlag_formalScale_inverse i] at hmul
  exact IsUnit.of_mul_eq_one _ hmul

private theorem smallFlag_const_scalar_unit (r : ℂ) (hr : r ≠ 0) :
    IsUnit (flagConstant (b := b) m (fun _ => r)) := by
  have hmul : flagConstant (b := b) m (fun _ => r) *
      flagConstant m (fun _ => r⁻¹) = 1 := by
    calc
      flagConstant (b := b) m (fun _ => r) * flagConstant m (fun _ => r⁻¹) =
        flagConstant m (fun _ => r * r⁻¹) := by
          exact (smallFlag_const_mul analyticAt_const analyticAt_const).symm
      _ = flagConstant m (fun _ => (1 : ℂ)) := by
        apply smallFlag_const_congr
        exact Filter.Eventually.of_forall fun _ => by simp [hr]
      _ = 1 := smallFlag_const_one
  exact IsUnit.of_mul_eq_one _ hmul

private theorem smallFlag_const_scalar_inverse (r : ℂ) (hr : r ≠ 0) :
    Ring.inverse (flagConstant (b := b) m (fun _ => r)) =
      flagConstant m (fun _ => r⁻¹) := by
  have hmul : flagConstant (b := b) m (fun _ => r) *
      flagConstant m (fun _ => r⁻¹) = 1 := by
    calc
      flagConstant (b := b) m (fun _ => r) * flagConstant m (fun _ => r⁻¹) =
        flagConstant m (fun _ => r * r⁻¹) := by
          exact (smallFlag_const_mul analyticAt_const analyticAt_const).symm
      _ = flagConstant m (fun _ => (1 : ℂ)) := by
        apply smallFlag_const_congr
        exact Filter.Eventually.of_forall fun _ => by simp [hr]
      _ = 1 := smallFlag_const_one
  have hu : IsUnit (flagConstant (b := b) m (fun _ => r)) := IsUnit.of_mul_eq_one _ hmul
  calc
    Ring.inverse (flagConstant (b := b) m (fun _ => r)) =
      Ring.inverse (flagConstant m (fun _ => r)) *
        (flagConstant m (fun _ => r) * flagConstant m (fun _ => r⁻¹)) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (flagConstant m (fun _ => r)) * flagConstant m (fun _ => r)) *
        flagConstant m (fun _ => r⁻¹) := by ring
    _ = flagConstant m (fun _ => r⁻¹) := by
      rw [Ring.inverse_mul_cancel _ hu, one_mul]

private theorem smallFlag_clock_real {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) (c : Fin 2)
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    (Y.clock c).value (complexify t) =
      ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ) := by
  rw [(Y.clock c).real_agreement t ht]

private theorem smallFlag_formalScale_pow (i : Fin m) (p : ℕ) :
    formalScale D i ^ p =
      flagMonomial (b := b) m (-((p : ℝ) • F.coefficient i)) *
        flagConstant m (fun t => ((Real.exp ((p : ℝ) * D.background t i) : ℝ) : ℂ)) := by
  let B : Space n → ℝ := fun t => D.background t i
  have hB : AnalyticAt ℝ B b := analyticAt_pi_iff.mp
    (D.background_analytic b D.ordinary_contains) i
  induction p with
  | zero =>
      simp [formalScale, smallFlag_monomial_zero, smallFlag_const_one]
  | succ p ih =>
      have hconst : flagConstant (b := b) m
          (fun t => ((Real.exp (((p + 1 : ℕ) : ℝ) * B t) : ℝ) : ℂ)) =
          flagConstant m (fun t => ((Real.exp ((p : ℝ) * B t) : ℝ) : ℂ)) *
            flagConstant m (fun t => ((Real.exp (B t) : ℝ) : ℂ)) := by
        calc
          flagConstant (b := b) m
              (fun t => ((Real.exp (((p + 1 : ℕ) : ℝ) * B t) : ℝ) : ℂ)) =
            flagConstant m (fun t => ((Real.exp ((p : ℝ) * B t + B t) : ℝ) : ℂ)) := by
              exact smallFlag_const_congr (Filter.Eventually.of_forall fun t => by
                congr 1
                simp only [Nat.cast_succ]
                ring)
          _ = _ := smallFlag_const_exp_add (analyticAt_const.mul hB) hB
      have hmon : flagMonomial (b := b) m (-((p : ℝ) • F.coefficient i)) *
          flagMonomial m (-F.coefficient i) =
          flagMonomial m (-(((p + 1 : ℕ) : ℝ) • F.coefficient i)) := by
        have hv : -((p : ℝ) • F.coefficient i) + -F.coefficient i =
            -(((p + 1 : ℕ) : ℝ) • F.coefficient i) := by
          ext j
          simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
          ring
        calc
          flagMonomial (b := b) m (-((p : ℝ) • F.coefficient i)) *
              flagMonomial m (-F.coefficient i) =
            flagMonomial m (-((p : ℝ) • F.coefficient i) + -F.coefficient i) :=
              smallFlag_monomial_mul _ _
          _ = _ := by rw [hv]
      calc
        formalScale D i ^ (p + 1) = formalScale D i ^ p * formalScale D i := by rw [pow_succ]
        _ = (flagMonomial (b := b) m (-((p : ℝ) • F.coefficient i)) *
            flagConstant m (fun t => ((Real.exp ((p : ℝ) * B t) : ℝ) : ℂ))) *
            (flagMonomial m (-F.coefficient i) *
              flagConstant m (fun t => ((Real.exp (B t) : ℝ) : ℂ))) := by
                rw [ih]
                unfold formalScale
                rfl
        _ = (flagMonomial (b := b) m (-((p : ℝ) • F.coefficient i)) *
              flagMonomial m (-F.coefficient i)) *
            (flagConstant m (fun t => ((Real.exp ((p : ℝ) * B t) : ℝ) : ℂ)) *
              flagConstant m (fun t => ((Real.exp (B t) : ℝ) : ℂ))) := by ring
        _ = flagMonomial (b := b) m (-(((p + 1 : ℕ) : ℝ) • F.coefficient i)) *
            (flagConstant m (fun t => ((Real.exp ((p : ℝ) * B t) : ℝ) : ℂ)) *
              flagConstant m (fun t => ((Real.exp (B t) : ℝ) : ℂ))) := by rw [hmon]
        _ = flagMonomial (b := b) m (-(((p + 1 : ℕ) : ℝ) • F.coefficient i)) *
            flagConstant m (fun t => ((Real.exp (((p + 1 : ℕ) : ℝ) * B t) : ℝ) : ℂ)) := by
              rw [← hconst]

private theorem smallFlag_charge_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (hν0 : ν ≠ 0) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => fastSlotAt g y.1 .charge trivial) =
      formalDecayRate D (A.clockExpression 0) ν * formalScale D (g.leadingNode 0) ^
        smallLeadPower S ν * formalDecayRate D (A.clockExpression 1)
          (-((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ))) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let lead := g.leadingNode 0
  let p := smallLeadPower S ν
  let σ := mixedSmallSlopeShift S ν
  let ω := (smallOmega S : ℝ)
  let s : FastSlotIndex g := ⟨.charge, by simp [FastSlot.Valid]⟩
  let t := fastSlotEquiv g s
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 .charge trivial) = fun y => y.1 t := by
    funext y
    rfl
  rw [hfun, P.flagEvaluation_coordinate t]
  have hback : (fastSlotEquiv g).symm t = s := by
    dsimp [t]
    exact Equiv.symm_apply_apply (fastSlotEquiv g) s
  have hrow : g.clockRow 0 = (A.primary (g.primaryIndex 0)).coefficient := rfl
  have hrow1 : g.clockRow 1 = (A.primary (g.primaryIndex 1)).coefficient := rfl
  have hex : P.exponent t = (ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient -
      (p : ℝ) • F.coefficient lead - (σ * ω) •
        (A.primary (g.primaryIndex 1)).coefficient := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 = _
    rw [hback]
    simp [smallSlotExponent, MixedUnbalancedGeometry.clockRow, otherMixedClock,
      fastChargeWeight, hν0, p, σ, ω, lead, s]
  have hbgA : AnalyticAt ℝ (fun x : Space n => D.background x lead) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) lead
  have ho0 : AnalyticAt ℝ (A.primary (g.primaryIndex 0)).ordinary.value b :=
    (A.primary (g.primaryIndex 0)).ordinary.analytic b D.ordinary_contains
  have ho1 : AnalyticAt ℝ (A.primary (g.primaryIndex 1)).ordinary.value b :=
    (A.primary (g.primaryIndex 1)).ordinary.analytic b D.ordinary_contains
  have hconst : flagConstant (b := b) m
      (fun x => ((Real.exp (p * D.background x lead - ν *
          (A.primary (g.primaryIndex 0)).ordinary.value x +
          (σ * ω) * (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) =
      flagConstant m (fun x => ((Real.exp (-(ν *
          (A.primary (g.primaryIndex 0)).ordinary.value x) : ℝ) : ℝ) : ℂ)) *
        flagConstant m (fun x => ((Real.exp (p * D.background x lead) : ℝ) : ℂ)) *
        flagConstant m (fun x => ((Real.exp ((σ * ω) *
          (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) := by
    have hf0 : AnalyticAt ℝ
        (fun x : Space n => -(ν * (A.primary (g.primaryIndex 0)).ordinary.value x)) b :=
      (analyticAt_const.mul ho0).neg
    have hfp : AnalyticAt ℝ (fun x : Space n => p * D.background x lead) b :=
      analyticAt_const.mul hbgA
    have hf1 : AnalyticAt ℝ (fun x : Space n => (σ * ω) *
        (A.primary (g.primaryIndex 1)).ordinary.value x) b := analyticAt_const.mul ho1
    have hsum : flagConstant (b := b) m (fun x =>
        ((Real.exp ((-(ν * (A.primary (g.primaryIndex 0)).ordinary.value x) +
          p * D.background x lead) + (σ * ω) *
            (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) =
        flagConstant m (fun x => ((Real.exp (-(ν *
            (A.primary (g.primaryIndex 0)).ordinary.value x) : ℝ) : ℝ) : ℂ)) *
          flagConstant m (fun x => ((Real.exp (p * D.background x lead) : ℝ) : ℂ)) *
          flagConstant m (fun x => ((Real.exp ((σ * ω) *
            (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) := by
      calc
        _ = flagConstant m (fun x => ((Real.exp (-(ν *
              (A.primary (g.primaryIndex 0)).ordinary.value x) +
              p * D.background x lead) : ℝ) : ℂ)) *
            flagConstant m (fun x => ((Real.exp ((σ * ω) *
              (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) :=
              smallFlag_const_exp_add (hf0.add hfp) hf1
        _ = _ := by rw [smallFlag_const_exp_add hf0 hfp]
    calc
      _ = flagConstant m (fun x => ((Real.exp ((-(ν *
            (A.primary (g.primaryIndex 0)).ordinary.value x) +
            p * D.background x lead) + (σ * ω) *
              (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) := by
            apply smallFlag_const_congr
            filter_upwards [] with x
            congr 1
            ring
      _ = _ := hsum
  have hfactor : flagConstant (b := b) m
      (fun x => P.factor t (complexify x)) =
      flagConstant m (fun x => ((Real.exp (p * D.background x lead - ν *
          (A.primary (g.primaryIndex 0)).ordinary.value x +
          (σ * ω) * (A.primary (g.primaryIndex 1)).ordinary.value x) : ℝ) : ℂ)) := by
    apply smallFlag_const_congr
    filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with x hx
    change smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1 (complexify x) = _
    rw [hback]
    change smallSlotFactor g Y ν s.1 (complexify x) = _
    simp [s, smallSlotFactor, fastSlotFactor]
    have hother : otherMixedClock (0 : Fin 2) = 1 := by decide
    rw [hother]
    rw [E.real_agreement x hx lead, smallFlag_clock_real Y 0 hx,
      smallFlag_clock_real Y 1 hx, g.primary_eq 0, g.primary_eq 1]
    simp only [clockOrdinaryPart]
    congr 1
    push_cast
    simp [fastChargeWeight, hν0, p, σ, ω]
  have hmon : flagMonomial (b := b) m
      ((ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient -
        (p : ℝ) • F.coefficient lead - (σ * ω) •
          (A.primary (g.primaryIndex 1)).coefficient) =
      flagMonomial m ((ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient) *
        flagMonomial m (-((p : ℝ) • F.coefficient lead)) *
        flagMonomial m ((-(σ * ω) : ℝ) • (A.primary (g.primaryIndex 1)).coefficient) := by
    have hv : (ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient -
        (p : ℝ) • F.coefficient lead - (σ * ω) •
          (A.primary (g.primaryIndex 1)).coefficient =
        ((ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient +
          -((p : ℝ) • F.coefficient lead)) +
          (-(σ * ω) : ℝ) • (A.primary (g.primaryIndex 1)).coefficient := by
      ext j
      simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hv]
    calc
      flagMonomial (b := b) m
          (((ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient +
            -((p : ℝ) • F.coefficient lead)) +
            (-(σ * ω) : ℝ) • (A.primary (g.primaryIndex 1)).coefficient) =
        flagMonomial m ((ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient +
            -((p : ℝ) • F.coefficient lead)) *
          flagMonomial m ((-(σ * ω) : ℝ) • (A.primary (g.primaryIndex 1)).coefficient) :=
            (smallFlag_monomial_mul _ _).symm
      _ = (flagMonomial m ((ν : ℝ) • (A.primary (g.primaryIndex 0)).coefficient) *
            flagMonomial m (-((p : ℝ) • F.coefficient lead))) *
          flagMonomial m ((-(σ * ω) : ℝ) • (A.primary (g.primaryIndex 1)).coefficient) := by
            rw [← smallFlag_monomial_mul]
  rw [hex, hfactor, hconst, hmon, g.primary_eq 0, g.primary_eq 1, smallFlag_formalScale_pow]
  simp only [formalDecayRate]
  rw [show (-(σ * ω) : ℝ) = -((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) by
    rfl]
  simp [p, σ, ω] <;> ac_rfl

private theorem smallFlag_leadInverse_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => fastSlotAt g y.1 (.leadInverse c) trivial) =
        Ring.inverse (formalScale D (g.leadingNode c)) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let s : FastSlotIndex g := ⟨.leadInverse c, by simp [FastSlot.Valid]⟩
  let t := fastSlotEquiv g s
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 (.leadInverse c) trivial) = fun y => y.1 t := by
    funext y
    rfl
  rw [hfun, P.flagEvaluation_coordinate t]
  have hback : (fastSlotEquiv g).symm t = s := by
    dsimp [t]
    exact Equiv.symm_apply_apply (fastSlotEquiv g) s
  have hex : P.exponent t = F.coefficient (g.leadingNode c) := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 = _
    rw [hback]
    simp [smallSlotExponent, fastSlotExponent, s]
  rw [hex]
  have hfact : flagConstant (b := b) m
      (fun x => P.factor t (complexify x)) =
      flagConstant m (fun x => ((Real.exp (-D.background x (g.leadingNode c)) : ℝ) : ℂ)) := by
    apply smallFlag_const_congr
    filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with x hx
    change smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1 (complexify x) = _
    rw [hback]
    change smallSlotFactor g Y ν s.1 (complexify x) = _
    simp [s, smallSlotFactor, fastSlotFactor]
    rw [E.real_agreement x hx (g.leadingNode c)]
  rw [hfact, smallFlag_formalScale_inverse]

private theorem smallFlag_inverseSlot_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => fastSlotAt g y.1 .inverse trivial) =
        Ring.inverse (formalScale D g.ratioNode) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let s : FastSlotIndex g := ⟨.inverse, by simp [FastSlot.Valid]⟩
  let t := fastSlotEquiv g s
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 .inverse trivial) = fun y => y.1 t := by
    funext y
    rfl
  rw [hfun, P.flagEvaluation_coordinate t]
  have hback : (fastSlotEquiv g).symm t = s := by
    dsimp [t]
    exact Equiv.symm_apply_apply (fastSlotEquiv g) s
  have hex : P.exponent t = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 = _
    rw [hback]
    simp [smallSlotExponent, fastSlotExponent, s]
  rw [hex]
  have hfact : flagConstant (b := b) m
      (fun x => P.factor t (complexify x)) =
      flagConstant m (fun x => ((Real.exp (-D.background x g.ratioNode) : ℝ) : ℂ)) := by
    apply smallFlag_const_congr
    filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with x hx
    change smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1 (complexify x) = _
    rw [hback]
    change smallSlotFactor g Y ν s.1 (complexify x) = _
    simp [s, smallSlotFactor, fastSlotFactor]
    rw [E.real_agreement x hx g.ratioNode]
  rw [hfact, smallFlag_formalScale_inverse]

private theorem smallFlag_shift_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => fastSlotAt g y.1 .shift trivial) =
      formalDecayRate D (A.clockExpression 1) (smallOmega S : ℝ) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let s : FastSlotIndex g := ⟨.shift, by simp [FastSlot.Valid]⟩
  let t := fastSlotEquiv g s
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 .shift trivial) = fun y => y.1 t := by
    funext y
    rfl
  rw [hfun, P.flagEvaluation_coordinate t]
  have hback : (fastSlotEquiv g).symm t = s := by
    dsimp [t]
    exact Equiv.symm_apply_apply (fastSlotEquiv g) s
  have hex : P.exponent t = (smallOmega S : ℝ) •
      (A.primary (g.primaryIndex 1)).coefficient := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 = _
    rw [hback]
    simp [smallSlotExponent, fastSlotExponent, otherMixedClock,
      MixedUnbalancedGeometry.clockRow, s]
  rw [hex, g.primary_eq 1]
  congr 1
  apply smallFlag_const_congr
  filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with x hx
  change smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1 (complexify x) = _
  rw [hback]
  change smallSlotFactor g Y ν s.1 (complexify x) = _
  simp [s, smallSlotFactor, fastSlotFactor]
  have hother : otherMixedClock (0 : Fin 2) = 1 := by decide
  rw [hother]
  rw [smallFlag_clock_real Y 1 hx, g.primary_eq 1]
  simp [clockOrdinaryPart]

private theorem smallFlag_analyticAt_mixedComplexLayout (y : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

private theorem smallFlag_analyticAt_fastCoefficientPoint
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z : ComplexSpace n => fastCoefficientPoint Y z) w := by
  rcases hw with ⟨⟨⟨_, _⟩, _⟩, hbounded⟩
  have hvalues : AnalyticAt ℂ (fun z => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact (Y.bounded j).analytic w (Set.mem_iInter.mp hbounded j)
  have hlayout : AnalyticAt ℂ (fun z => mixedComplexLayout C
      (fun j => (Y.bounded j).value z)) w :=
    (smallFlag_analyticAt_mixedComplexLayout _).comp hvalues
  have hcoeff : AnalyticAt ℂ (fun z =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  simpa [fastCoefficientPoint] using hcoeff

private theorem smallFlag_mixedComplexLayout_complexify (x : Space a) :
    mixedComplexLayout C (complexify x) = mixedDirection (C.layout x) := by
  classical
  let mixedDirectionLinear : MixedArguments S.left.count S.right.count S.ordinaryDimension →ₗ[ℝ]
      ((ℂ × ℂ) × MixedCoefficientPoint S) := {
    toFun := mixedDirection
    map_add' := by
      intro u v
      rcases u with ⟨L, W, e, d, z, η⟩
      rcases v with ⟨L', W', e', d', z', η'⟩
      ext <;> simp [mixedDirection, complexify]
    map_smul' := by
      intro r u
      rcases u with ⟨L, W, e, d, z, η⟩
      ext <;> simp [mixedDirection, complexify]
  }
  have hx : x = ∑ j : Fin a, x j • (Pi.single j (1 : ℝ) : Space a) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    mixedComplexLayout C (complexify x) =
        ∑ j : Fin a, (x j : ℂ) • mixedDirection (C.layout (Pi.single j 1)) := rfl
    _ = mixedDirection (C.layout x) := by
      change (∑ j : Fin a, (x j : ℂ) • mixedDirection (C.layout (Pi.single j 1))) =
        mixedDirectionLinear (C.layout x)
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul]
      simp [mixedDirectionLinear, Complex.real_smul]

private theorem smallFlag_fastCoefficientPoint_real
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    fastCoefficientPoint Y (complexify t) = mixedKernelPoint C (A.boundedArguments t) := by
  have hvalues : (fun j => (Y.bounded j).value (complexify t)) =
      complexify (A.boundedArguments t) := by
    funext j
    rw [(Y.bounded j).real_agreement t ht]
    rfl
  rw [fastCoefficientPoint, hvalues, smallFlag_mixedComplexLayout_complexify]
  simp [mixedDirection, mixedKernelPoint]

private theorem smallFlag_eval_coefficient {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν)
    (f : MixedCoefficientPoint S → ℂ)
    (hf : AnalyticAt ℂ f (fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)))) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => f (fastCoefficientPoint (fastChartData A) y.2)) =
        flagConstant m fun t => f (mixedKernelPoint C (A.boundedArguments t)) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  have hbE : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hbY : complexify b ∈ Y.ordinaryDomain := by
    refine ⟨⟨⟨E.ball_domain b hbE, (Y.clock 0).ball_domain b hbE⟩,
      (Y.clock 1).ball_domain b hbE⟩, Set.mem_iInter.2 ?_⟩
    intro j
    exact (Y.bounded j).ball_domain b hbE
  have hfast : AnalyticAt ℂ (fun w => fastCoefficientPoint Y w) (complexify b) :=
    smallFlag_analyticAt_fastCoefficientPoint Y (complexify b) hbY
  have hf' : AnalyticAt ℂ (fun w => f (fastCoefficientPoint Y w)) (complexify b) := by
    exact hf.comp hfast
  obtain ⟨ρ, hρ, hH⟩ := hf'.exists_ball_analyticOnNhd
  have heval := P.flagEvaluation_ordinary
    (h := fun w => f (fastCoefficientPoint Y w)) (V := Metric.ball (complexify b) ρ)
    Metric.isOpen_ball (Metric.mem_ball_self hρ) hH
  rw [heval]
  apply smallFlag_const_congr
  filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with t ht
  exact congrArg f (smallFlag_fastCoefficientPoint_real Y ht)

private theorem smallFlag_ratioUnit_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) : AnalyticOnNhd ℂ (g.ratioUnit E) Y.ordinaryDomain := by
  have hbg (l : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).mono (by
      intro w hw
      exact hw.1.1.1)
  have harg : AnalyticOnNhd ℂ
      (fun w => E.background w (g.leadingNode 0) -
        E.background w (g.leadingNode 1) - E.background w g.ratioNode) Y.ordinaryDomain :=
    (hbg (g.leadingNode 0)).sub (hbg (g.leadingNode 1)) |>.sub (hbg g.ratioNode)
  change AnalyticOnNhd ℂ
    (fun w => ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) *
      Complex.exp (E.background w (g.leadingNode 0) -
        E.background w (g.leadingNode 1) - E.background w g.ratioNode)) _
  exact analyticOnNhd_const.mul harg.cexp

private theorem smallFlag_ratioUnit_ne {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (w : ComplexSpace n) :
    g.ratioUnit E w ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  apply mul_ne_zero
  · exact_mod_cast (div_ne_zero (g.leading_pos 0).ne' (g.leading_pos 1).ne')
  · exact Complex.exp_ne_zero _

private theorem smallFlag_ratioUnit_germ {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    flagConstant (b := b) m
        (fun t => g.ratioUnit (fastExtension D) (complexify t)) =
      flagConstant m (fun _ => ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ)) *
        flagConstant m (fun t => ((Real.exp (D.background t (g.leadingNode 0) -
          D.background t (g.leadingNode 1) - D.background t g.ratioNode) : ℝ) : ℂ)) := by
  let E := fastExtension D
  let δ : Space n → ℝ := fun t => D.background t (g.leadingNode 0) -
    D.background t (g.leadingNode 1) - D.background t g.ratioNode
  have hB0 : AnalyticAt ℝ (fun t : Space n => D.background t (g.leadingNode 0)) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) (g.leadingNode 0)
  have hB1 : AnalyticAt ℝ (fun t : Space n => D.background t (g.leadingNode 1)) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) (g.leadingNode 1)
  have hBk : AnalyticAt ℝ (fun t : Space n => D.background t g.ratioNode) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) g.ratioNode
  have hδ : AnalyticAt ℝ δ b := by
    dsimp [δ]
    exact (hB0.sub hB1).sub hBk
  have hpoint : (fun t : Space n => g.ratioUnit E (complexify t)) =ᶠ[nhds b]
      (fun t => ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) *
        ((Real.exp (δ t) : ℝ) : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with t ht
    unfold MixedUnbalancedGeometry.ratioUnit
    simp [otherMixedClock]
    rw [E.real_agreement t ht (g.leadingNode 0), E.real_agreement t ht (g.leadingNode 1),
      E.real_agreement t ht g.ratioNode]
    simp [δ, Complex.ofReal_exp, Complex.ofReal_sub]
  calc
    flagConstant (b := b) m (fun t => g.ratioUnit E (complexify t)) =
      flagConstant m (fun t => ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) *
        ((Real.exp (δ t) : ℝ) : ℂ)) := smallFlag_const_congr hpoint
    _ = _ := smallFlag_const_mul analyticAt_const (smallFlag_analyticAt_exp hδ)

private theorem smallFlag_eval_ratioUnit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    let Y := fastChartData A
    let P := smallBasePres g Y ν hν
    P.flagEvaluation (fun y => g.ratioUnit (fastExtension D) y.2) =
      flagConstant m (fun t => g.ratioUnit (fastExtension D) (complexify t)) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  have hbE : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hbY : complexify b ∈ Y.ordinaryDomain := by
    refine ⟨⟨⟨E.ball_domain b hbE, (Y.clock 0).ball_domain b hbE⟩,
      (Y.clock 1).ball_domain b hbE⟩, Set.mem_iInter.2 ?_⟩
    intro j
    exact (Y.bounded j).ball_domain b hbE
  exact P.flagEvaluation_ordinary (h := g.ratioUnit E) (V := Y.ordinaryDomain)
    (isOpen_mixedChartData_ordinaryDomain Y) hbY (smallFlag_ratioUnit_analytic g Y)

private theorem smallFlag_eval_ratioUnit_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    let Y := fastChartData A
    let P := smallBasePres g Y ν hν
    P.flagEvaluation (fun y => (g.ratioUnit (fastExtension D) y.2)⁻¹) =
      Ring.inverse (flagConstant m (fun t => g.ratioUnit (fastExtension D) (complexify t))) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  have hbE : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hbY : complexify b ∈ Y.ordinaryDomain := by
    refine ⟨⟨⟨E.ball_domain b hbE, (Y.clock 0).ball_domain b hbE⟩,
      (Y.clock 1).ball_domain b hbE⟩, Set.mem_iInter.2 ?_⟩
    intro j
    exact (Y.bounded j).ball_domain b hbE
  have hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧
      complexify b ∈ V ∧ ∀ (y : (Fin P.count → ℂ) × ComplexSpace n),
        y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V →
        g.ratioUnit E y.2 * (g.ratioUnit E y.2)⁻¹ = 1 := by
    refine ⟨1, Y.ordinaryDomain, one_pos,
      isOpen_mixedChartData_ordinaryDomain Y, hbY, ?_⟩
    intro y hy
    exact mul_inv_cancel₀ (smallFlag_ratioUnit_ne g y.2)
  have hInvEval := P.flagEvaluation_inverse
    (smallFlag_sa_ordinary P (g.ratioUnit E) (isOpen_mixedChartData_ordinaryDomain Y)
      hbY (smallFlag_ratioUnit_analytic g Y))
    (smallFlag_sa_ordinary P (fun w => (g.ratioUnit E w)⁻¹)
      (isOpen_mixedChartData_ordinaryDomain Y) hbY
      ((smallFlag_ratioUnit_analytic g Y).inv fun w hw => smallFlag_ratioUnit_ne g w)) hfg
  have hUnitEval : P.flagEvaluation (fun y => g.ratioUnit E y.2) =
      flagConstant m (fun t => g.ratioUnit E (complexify t)) := by
    simpa [P, Y, E] using smallFlag_eval_ratioUnit g ν hν
  rw [hUnitEval] at hInvEval
  simpa [P] using hInvEval

private theorem smallFlag_theta_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    let P := smallBasePres g (fastChartData A) ν hν
    P.flagEvaluation (fun y => smallTheta g c y.1) =
      ∑ t : Fin P.count,
        flagConstant m (fun _ => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) *
          P.flagEvaluation (fun y => y.1 t) := by
  classical
  dsimp only
  let P := smallBasePres g (fastChartData A) ν hν
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallTheta g c y.1) =
      fun y => ∑ t : Fin P.count,
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t := by
    funext y
    rfl
  rw [hfun]
  have hsum := smallFlag_eval_sum P Finset.univ
    (fun t : Fin P.count => fun y =>
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t)
    (fun t _ => smallFlag_sa_mul P (smallFlag_sa_const P _)
      (smallFlag_sa_coord P t))
  calc
    P.flagEvaluation (fun y => ∑ t : Fin P.count,
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t) =
      ∑ t : Fin P.count, P.flagEvaluation
        (fun y => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t) := by
          simpa using hsum
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      exact smallFlag_eval_mul_const P
        (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) (smallFlag_sa_coord P t)

private theorem smallFlag_analyticAt_theta {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y => smallTheta g c y.1) y := by
  unfold smallTheta
  exact Finset.analyticAt_fun_sum _ fun t _ =>
    (analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_fst t))

private theorem smallFlag_theta_norm_lt_half {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2)
    {z : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hz : ‖z‖ < 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))):
    ‖smallTheta g c z‖ < 1 / 2 := by
  let K₀ : ℝ := ∑ t : Fin (Fintype.card (FastSlotIndex g)),
    ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKρ : K₀ * (1 / (2 * (K₀ + 1))) < 1 / 2 := by
    have hden : 0 < 2 * (K₀ + 1) := by positivity
    rw [show K₀ * (1 / (2 * (K₀ + 1))) = K₀ / (2 * (K₀ + 1)) by ring,
      div_lt_iff₀ hden]
    nlinarith
  have hsum : ‖smallTheta g c z‖ ≤ K₀ * ‖z‖ := by
    unfold smallTheta
    calc
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤
        ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
      _ = ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * ‖z t‖ := by simp [norm_mul]
      _ ≤ ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * ‖z‖ := by
        apply Finset.sum_le_sum
        intro t ht
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z t) (norm_nonneg _)
      _ = K₀ * ‖z‖ := by simp [K₀, Finset.sum_mul]
  have hz' : ‖z‖ < 1 / (2 * (K₀ + 1)) := by simpa [K₀] using hz
  exact lt_of_le_of_lt hsum (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hz'.le hK₀) hKρ)

private theorem smallFlag_sa_theta_raw {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g Y ν hν).SmallAnalytic (fun y => smallTheta g c y.1) := by
  let P := smallBasePres g Y ν hν
  unfold smallTheta
  exact smallFlag_sa_sum P Finset.univ
    (fun t => fun y => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t)
    (fun t _ => smallFlag_sa_mul P (smallFlag_sa_const P _)
      (smallFlag_sa_coord P t))

private theorem smallFlag_sa_theta {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g Y ν hν).SmallAnalytic (fun y => 1 + smallTheta g c y.1) := by
  let P := smallBasePres g Y ν hν
  exact smallFlag_sa_add P (smallFlag_sa_const P 1)
    (smallFlag_sa_theta_raw g Y ν hν c)

private theorem smallFlag_sa_inv_one_add_theta {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g Y ν hν).SmallAnalytic
      (fun y => (1 + smallTheta g c y.1)⁻¹) := by
  let P := smallBasePres g Y ν hν
  let ρ : ℝ := 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
    ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  refine ⟨ρ, Set.univ, hρ, isOpen_univ, Set.mem_univ _, ?_⟩
  intro y hy
  have hyball : y.1 ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) ρ := hy.1
  have hdist : dist y.1 0 < ρ := Metric.mem_ball.mp hyball
  have hy' : ‖y.1‖ < ρ := by
    simpa [dist_eq_norm] using hdist
  have hsmall : ‖smallTheta g c y.1‖ < 1 / 2 := by
    exact smallFlag_theta_norm_lt_half g c (by
      change ‖y.1‖ < 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))
      simpa only [ρ] using hy')
  have hne : 1 + smallTheta g c y.1 ≠ 0 := by
    intro hz
    have hval : smallTheta g c y.1 = -1 := by linear_combination hz
    rw [hval] at hsmall
    norm_num at hsmall
  exact (analyticAt_const.add (smallFlag_analyticAt_theta g c y)).inv hne

private theorem smallFlag_sa_inv_clockBlock {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g Y ν hν).SmallAnalytic
      (fun y => ((g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1))⁻¹) := by
  let P := smallBasePres g Y ν hν
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      ((g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1))⁻¹) =
      fun y => (g.leadingCoeff c : ℂ)⁻¹ * (1 + smallTheta g c y.1)⁻¹ := by
    funext y
    simp [mul_inv_rev, mul_comm]
  rw [hfun]
  exact smallFlag_sa_mul P (smallFlag_sa_const P _)
    (smallFlag_sa_inv_one_add_theta g Y ν hν c)

private theorem smallFlag_theta_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2)
    {z : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hz : ‖z‖ < 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))):
    1 + smallTheta g c z ≠ 0 := by
  have hsmall : ‖smallTheta g c z‖ < 1 / 2 := smallFlag_theta_norm_lt_half g c hz
  intro hz0
  have hval : smallTheta g c z = -1 := by linear_combination hz0
  rw [hval] at hsmall
  norm_num at hsmall

private theorem smallFlag_theta_inverse_eval {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g Y ν hν).flagEvaluation (fun y => (1 + smallTheta g c y.1)⁻¹) =
      Ring.inverse ((smallBasePres g Y ν hν).flagEvaluation
        (fun y => 1 + smallTheta g c y.1)) := by
  let P := smallBasePres g Y ν hν
  let ρ : ℝ := 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
    ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hfg : ∃ (ρ' : ℝ) (V : Set (ComplexSpace n)), 0 < ρ' ∧ IsOpen V ∧
      complexify b ∈ V ∧ ∀ (y : (Fin P.count → ℂ) × ComplexSpace n),
        y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ' ×ˢ V →
        (1 + smallTheta g c y.1) * (1 + smallTheta g c y.1)⁻¹ = 1 := by
    refine ⟨ρ, Set.univ, hρ, isOpen_univ, Set.mem_univ _, ?_⟩
    intro y hy
    exact mul_inv_cancel₀ (smallFlag_theta_ne_zero g c (by
      have hyball : y.1 ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) ρ := hy.1
      have hdist : dist y.1 0 < ρ := Metric.mem_ball.mp hyball
      have hy' : ‖y.1‖ < ρ := by
        simpa [dist_eq_norm] using hdist
      change ‖y.1‖ < 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))
      simpa only [ρ] using hy'))
  exact P.flagEvaluation_inverse (smallFlag_sa_theta g Y ν hν c)
    (smallFlag_sa_inv_one_add_theta g Y ν hν c) hfg

private theorem smallFlag_formalScale_ratio (i j : Fin m) :
    formalScale D i * Ring.inverse (formalScale D j) =
      flagMonomial (b := b) m (F.coefficient j - F.coefficient i) *
        flagConstant m (fun t => ((Real.exp (D.background t i - D.background t j) : ℝ) : ℂ)) := by
  have hbi : AnalyticAt ℝ (fun t : Space n => D.background t i) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) i
  have hbj : AnalyticAt ℝ (fun t : Space n => D.background t j) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) j
  have hconst : flagConstant (b := b) m
      (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ) *
        ((Real.exp (-D.background t j) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (D.background t i - D.background t j) : ℝ) : ℂ)) := by
    apply smallFlag_const_congr
    exact Filter.Eventually.of_forall fun t => by
      have he : Real.exp (D.background t i - D.background t j) =
          Real.exp (D.background t i) * Real.exp (-D.background t j) := by
        rw [Real.exp_sub, Real.exp_neg]
        ring
      simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal he.symm
  have hmon : flagMonomial (b := b) m (-(F.coefficient i)) *
      flagMonomial m (F.coefficient j) =
      flagMonomial m (F.coefficient j - F.coefficient i) := by
    rw [smallFlag_monomial_mul]
    congr 1
    ext l
    simp [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  rw [← smallFlag_formalScale_inverse j]
  unfold formalScale
  calc
    (flagMonomial (b := b) m (-(F.coefficient i)) *
        flagConstant m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ))) *
        (flagMonomial m (F.coefficient j) *
          flagConstant m (fun t => ((Real.exp (-D.background t j) : ℝ) : ℂ))) =
      (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial m (F.coefficient j)) *
        (flagConstant m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (-D.background t j) : ℝ) : ℂ))) := by
            ring
    _ = (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial m (F.coefficient j)) *
        flagConstant m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ) *
          ((Real.exp (-D.background t j) : ℝ) : ℂ)) := by
            have hmul : flagConstant (b := b) m
                (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ) *
                  ((Real.exp (-D.background t j) : ℝ) : ℂ)) =
                flagConstant m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)) *
                  flagConstant m (fun t => ((Real.exp (-D.background t j) : ℝ) : ℂ)) := by
              convert smallFlag_const_mul (smallFlag_analyticAt_exp hbi)
                (smallFlag_analyticAt_exp hbj.neg) using 1 <;> rfl
            rw [← hmul]
    _ = _ := by rw [hmon, hconst]

private theorem smallFlag_formalScale_log_tie {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    formalScale D (g.leadingNode 0) =
      formalScale D (g.leadingNode 1) * formalScale D g.ratioNode *
        flagConstant m (fun t => ((Real.exp (D.background t (g.leadingNode 0) -
          D.background t (g.leadingNode 1) - D.background t g.ratioNode) : ℝ) : ℂ)) := by
  let i := g.leadingNode 0
  let j := g.leadingNode 1
  let k := g.ratioNode
  let B0 : Space n → ℝ := fun t => D.background t i
  let B1 : Space n → ℝ := fun t => D.background t j
  let Bk : Space n → ℝ := fun t => D.background t k
  let δ : Space n → ℝ := fun t => B0 t - B1 t - Bk t
  have hB0 : AnalyticAt ℝ B0 b := analyticAt_pi_iff.mp
    (D.background_analytic b D.ordinary_contains) i
  have hB1 : AnalyticAt ℝ B1 b := analyticAt_pi_iff.mp
    (D.background_analytic b D.ordinary_contains) j
  have hBk : AnalyticAt ℝ Bk b := analyticAt_pi_iff.mp
    (D.background_analytic b D.ordinary_contains) k
  have hδ : AnalyticAt ℝ δ b := by
    dsimp [δ]
    exact (hB0.sub hB1).sub hBk
  have hmon : flagMonomial (b := b) m (-(F.coefficient i)) =
      flagMonomial m (-(F.coefficient j)) * flagMonomial m (-(F.coefficient k)) := by
    have hv : -(F.coefficient i) = -(F.coefficient j) + -(F.coefficient k) := by
      rw [g.log_row_tie]
      ext l
      simp [Pi.add_apply, Pi.neg_apply, otherMixedClock]
      ring
    rw [hv, smallFlag_monomial_mul]
  have hconst : flagConstant (b := b) m (fun t => ((Real.exp (B0 t) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (B1 t) : ℝ) : ℂ)) *
        flagConstant m (fun t => ((Real.exp (Bk t) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (δ t) : ℝ) : ℂ)) := by
    have hsum : flagConstant (b := b) m
        (fun t => ((Real.exp ((B1 t + Bk t) + δ t) : ℝ) : ℂ)) =
        flagConstant m (fun t => ((Real.exp (B1 t) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (Bk t) : ℝ) : ℂ)) *
            flagConstant m (fun t => ((Real.exp (δ t) : ℝ) : ℂ)) := by
      calc
        _ = flagConstant m (fun t => ((Real.exp (B1 t + Bk t) : ℝ) : ℂ)) *
              flagConstant m (fun t => ((Real.exp (δ t) : ℝ) : ℂ)) :=
                smallFlag_const_exp_add (hB1.add hBk) hδ
        _ = _ := by rw [smallFlag_const_exp_add hB1 hBk]
    calc
      flagConstant (b := b) m (fun t => ((Real.exp (B0 t) : ℝ) : ℂ)) =
        flagConstant m (fun t => ((Real.exp ((B1 t + Bk t) + δ t) : ℝ) : ℂ)) := by
          apply smallFlag_const_congr
          exact Filter.Eventually.of_forall fun t => by
            congr 1
            dsimp [δ, B0, B1, Bk]
            ring
      _ = _ := hsum
  unfold formalScale
  calc
    (flagMonomial (b := b) m (-(F.coefficient i)) *
        flagConstant m (fun t => ((Real.exp (B0 t) : ℝ) : ℂ))) =
      (flagMonomial m (-(F.coefficient j)) * flagMonomial m (-(F.coefficient k))) *
        (flagConstant m (fun t => ((Real.exp (B1 t) : ℝ) : ℂ)) *
          flagConstant m (fun t => ((Real.exp (Bk t) : ℝ) : ℂ)) *
            flagConstant m (fun t => ((Real.exp (δ t) : ℝ) : ℂ))) := by
              rw [hmon, hconst]
    _ = (flagMonomial m (-(F.coefficient j)) *
          flagConstant m (fun t => ((Real.exp (B1 t) : ℝ) : ℂ))) *
        (flagMonomial m (-(F.coefficient k)) *
          flagConstant m (fun t => ((Real.exp (Bk t) : ℝ) : ℂ))) *
          flagConstant m (fun t => ((Real.exp (δ t) : ℝ) : ℂ)) := by ring

private theorem smallFlag_thetaNode_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2)
    (l : Fin m) (hl : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => fastSlotAt g y.1 (.thetaNode c l) hl) =
        formalScale D l * Ring.inverse (formalScale D (g.leadingNode c)) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let s : FastSlotIndex g := ⟨.thetaNode c l, by
    change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
    exact hl⟩
  let t := fastSlotEquiv g s
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 (.thetaNode c l) hl) = fun y => y.1 t := by
    funext y
    rfl
  rw [hfun, P.flagEvaluation_coordinate t]
  have hback : (fastSlotEquiv g).symm t = s := by
    dsimp [t]
    exact Equiv.symm_apply_apply (fastSlotEquiv g) s
  have hex : P.exponent t = F.coefficient (g.leadingNode c) - F.coefficient l := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 = _
    rw [hback]
    simp [smallSlotExponent, fastSlotExponent, s]
  rw [hex]
  have hfact : flagConstant (b := b) m
      (fun x => P.factor t (complexify x)) =
      flagConstant m (fun x => ((Real.exp (D.background x l -
        D.background x (g.leadingNode c)) : ℝ) : ℂ)) := by
    apply smallFlag_const_congr
    filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with x hx
    change smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1 (complexify x) = _
    rw [hback]
    change smallSlotFactor g Y ν s.1 (complexify x) = _
    simp [s, smallSlotFactor, fastSlotFactor]
    rw [E.real_agreement x hx l, E.real_agreement x hx (g.leadingNode c)]
  rw [hfact, smallFlag_formalScale_ratio]

private theorem smallFlag_thetaOrdinary_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => fastSlotAt g y.1 (.thetaOrdinary c) trivial) =
        flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) *
          Ring.inverse (formalScale D (g.leadingNode c)) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let s : FastSlotIndex g := ⟨.thetaOrdinary c, by simp [FastSlot.Valid]⟩
  let t := fastSlotEquiv g s
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 (.thetaOrdinary c) trivial) = fun y => y.1 t := by
    funext y
    rfl
  rw [hfun, P.flagEvaluation_coordinate t]
  have hback : (fastSlotEquiv g).symm t = s := by
    dsimp [t]
    exact Equiv.symm_apply_apply (fastSlotEquiv g) s
  have hex : P.exponent t = F.coefficient (g.leadingNode c) := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 = _
    rw [hback]
    simp [smallSlotExponent, fastSlotExponent, s]
  rw [hex]
  have hfac : flagConstant (b := b) m
      (fun x => P.factor t (complexify x)) =
      flagConstant m (fun x => ((clockOrdinaryPart (A.clockExpression c) x : ℝ) : ℂ) *
        ((Real.exp (-D.background x (g.leadingNode c)) : ℝ) : ℂ)) := by
    apply smallFlag_const_congr
    filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with x hx
    change smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1 (complexify x) = _
    rw [hback]
    change smallSlotFactor g Y ν s.1 (complexify x) = _
    simp [s, smallSlotFactor, fastSlotFactor]
    rw [smallFlag_clock_real Y c hx, E.real_agreement x hx (g.leadingNode c)]
  rw [hfac]
  have ho : AnalyticAt ℝ (clockOrdinaryPart (A.clockExpression c)) b := by
    rw [g.primary_eq c]
    exact (A.primary (g.primaryIndex c)).ordinary.analytic b D.ordinary_contains
  have hoComplex : AnalyticAt ℝ
      (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp ho
  have hconst : flagConstant (b := b) m
      (fun x => ((clockOrdinaryPart (A.clockExpression c) x : ℝ) : ℂ) *
        ((Real.exp (-D.background x (g.leadingNode c)) : ℝ) : ℂ)) =
      flagConstant m (fun x => ((clockOrdinaryPart (A.clockExpression c) x : ℝ) : ℂ)) *
        flagConstant m (fun x => ((Real.exp (-D.background x (g.leadingNode c)) : ℝ) : ℂ)) :=
    smallFlag_const_mul hoComplex
      (smallFlag_analyticAt_exp (analyticAt_pi_iff.mp
        (D.background_analytic b D.ordinary_contains) (g.leadingNode c)).neg)
  calc
    flagMonomial (b := b) m (F.coefficient (g.leadingNode c)) *
        flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ) *
          ((Real.exp (-D.background t (g.leadingNode c)) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) *
        (flagMonomial m (F.coefficient (g.leadingNode c)) *
          flagConstant m (fun t => ((Real.exp (-D.background t (g.leadingNode c)) : ℝ) : ℂ))) := by
            rw [hconst]
            ring
    _ = flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) *
        Ring.inverse (formalScale D (g.leadingNode c)) := by
          rw [smallFlag_formalScale_inverse]

private theorem smallFlag_theta_scaled_sum {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    let Y := fastChartData A
    let P := smallBasePres g Y ν hν
    P.flagEvaluation (fun y => (g.leadingCoeff c : ℂ) * smallTheta g c y.1) =
      P.flagEvaluation (fun y => y.1
        (fastSlotEquiv g ⟨.thetaOrdinary c, by change True; trivial⟩)) +
        ∑ l : Fin m, if h : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c then
          flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
            P.flagEvaluation (fun y => y.1
              (fastSlotEquiv g ⟨.thetaNode c l, by
                change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
                exact h⟩)) else 0 := by
  classical
  dsimp only
  let Y := fastChartData A
  let P := smallBasePres g Y ν hν
  let a₀ : ℝ := g.leadingCoeff c
  let a₀ne : a₀ ≠ 0 := (g.leading_pos c).ne'
  let tOrd : Fin P.count := fastSlotEquiv g ⟨.thetaOrdinary c, by change True; trivial⟩
  let sourceFin (t : Fin P.count) : FlagArray m n b :=
    flagConstant m (fun _ => (a₀ : ℂ) * fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) *
      P.flagEvaluation (fun y => y.1 t)
  let sourceSlot (s : FastSlotIndex g) : FlagArray m n b :=
    sourceFin (fastSlotEquiv g s)
  let targetTerm : Option (Fin m) → FlagArray m n b
    | none => P.flagEvaluation (fun y => y.1 tOrd)
    | some l => if h : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c then
        flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
          P.flagEvaluation (fun y => y.1
            (fastSlotEquiv g ⟨.thetaNode c l, by
              change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
              exact h⟩))
      else 0
  let label (s : FastSlotIndex g) : Option (Fin m) :=
    match s.1 with
    | .thetaNode c' l => if c' = c then some l else none
    | .thetaOrdinary _ => none
    | _ => none
  have htheta : P.flagEvaluation (fun y => smallTheta g c y.1) =
      ∑ t : Fin P.count,
        flagConstant m (fun _ => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) *
          P.flagEvaluation (fun y => y.1 t) := by
    simpa [P] using smallFlag_theta_eval g ν hν c
  have hthetaSA : P.SmallAnalytic (fun y => smallTheta g c y.1) :=
    smallFlag_sa_theta_raw g Y ν hν c
  have hscaled : P.flagEvaluation
      (fun y => (a₀ : ℂ) * smallTheta g c y.1) =
      ∑ t : Fin P.count,
        flagConstant m (fun _ => (a₀ : ℂ) *
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) *
          P.flagEvaluation (fun y => y.1 t) := by
    rw [smallFlag_eval_mul_const P (a₀ : ℂ) hthetaSA, htheta, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    calc
      flagConstant m (fun _ => (a₀ : ℂ)) *
          (flagConstant m (fun _ => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) *
            P.flagEvaluation (fun y => y.1 t)) =
        (flagConstant m (fun _ => (a₀ : ℂ)) *
          flagConstant m (fun _ => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1)) *
            P.flagEvaluation (fun y => y.1 t) := by ring
      _ = _ := by
        rw [← smallFlag_const_mul analyticAt_const analyticAt_const]

  have hReindex : (∑ t : Fin P.count,
        flagConstant m (fun _ => (a₀ : ℂ) *
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1) *
          P.flagEvaluation (fun y => y.1 t)) =
      ∑ s : FastSlotIndex g, sourceSlot s := by
    have h := (Equiv.sum_comp (fastSlotEquiv g) sourceFin).symm
    calc
      (∑ t : Fin P.count, sourceFin t) =
          ∑ s : FastSlotIndex g, sourceFin (fastSlotEquiv g s) := h
      _ = ∑ s : FastSlotIndex g, sourceSlot s := by rfl

  have hactive (s : FastSlotIndex g) (hs : sourceSlot s ≠ 0) :
      (∃ l, s.1 = .thetaNode c l ∧ l ≠ g.leadingNode c ∧ g.clockRow c l ≠ 0) ∨
        s.1 = .thetaOrdinary c := by
    have hcoeff : fastThetaCoeff g c s.1 ≠ 0 := by
      intro hz
      apply hs
      simp [sourceSlot, sourceFin, hz, smallFlag_const_zero]
    rcases s with ⟨slot, hvalid⟩
    cases slot with
    | thetaNode c' l =>
        by_cases hcc : c' = c
        · subst c'
          exact Or.inl ⟨l, rfl, hvalid.2, hvalid.1⟩
        · simp [fastThetaCoeff, hcc] at hcoeff
    | thetaOrdinary c' =>
        by_cases hcc : c' = c
        · subst c'
          exact Or.inr rfl
        · simp [fastThetaCoeff, hcc] at hcoeff
    | charge => simp [fastThetaCoeff] at hcoeff
    | shift => simp [fastThetaCoeff] at hcoeff
    | shiftNode l => simp [fastThetaCoeff] at hcoeff
    | shiftOrdinary => simp [fastThetaCoeff] at hcoeff
    | inverse => simp [fastThetaCoeff] at hcoeff
    | leadInverse c' => simp [fastThetaCoeff] at hcoeff

  have hterm (s : FastSlotIndex g) (hs : sourceSlot s ≠ 0) :
      sourceSlot s = targetTerm (label s) := by
    rcases hactive s hs with ⟨l, hslot, hl, hrow⟩ | hslot
    · have hsEq : s = ⟨.thetaNode c l, by
          change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
          exact ⟨hrow, hl⟩⟩ := Subtype.ext hslot
      have hcoef : (a₀ : ℂ) * fastThetaCoeff g c (.thetaNode c l) =
          ((g.clockRow c l : ℝ) : ℂ) := by
        have hreal : a₀ * (g.clockRow c l / a₀) = g.clockRow c l := by
          calc
            a₀ * (g.clockRow c l / a₀) = (a₀ * a₀⁻¹) * g.clockRow c l := by
              rw [div_eq_mul_inv]
              ring
            _ = g.clockRow c l := by rw [mul_inv_cancel₀ a₀ne, one_mul]
        simpa [fastThetaCoeff, a₀, Complex.ofReal_mul] using congrArg Complex.ofReal hreal
      subst s
      simp [sourceSlot, sourceFin, targetTerm, label, hrow, hl, hcoef]
    · have hsEq : s = ⟨.thetaOrdinary c, by change True; trivial⟩ := Subtype.ext hslot
      have hcoef : (a₀ : ℂ) * fastThetaCoeff g c (.thetaOrdinary c) = 1 := by
        have hreal : a₀ * a₀⁻¹ = 1 := by
          exact mul_inv_cancel₀ a₀ne
        simpa [fastThetaCoeff, a₀, Complex.ofReal_mul] using congrArg Complex.ofReal hreal
      subst s
      simp [sourceSlot, sourceFin, targetTerm, label, hcoef, smallFlag_const_one, tOrd]
  have htermOrd : sourceSlot ⟨.thetaOrdinary c, by change True; trivial⟩ = targetTerm none := by
    have hcoef : (a₀ : ℂ) * fastThetaCoeff g c (.thetaOrdinary c) = 1 := by
      have hreal : a₀ * a₀⁻¹ = 1 := mul_inv_cancel₀ a₀ne
      simpa [fastThetaCoeff, a₀, Complex.ofReal_mul] using congrArg Complex.ofReal hreal
    simp [sourceSlot, sourceFin, targetTerm, label, hcoef, smallFlag_const_one, tOrd]
  have htermNode (l : Fin m) (h : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c) :
      sourceSlot ⟨.thetaNode c l, by
        change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
        exact h⟩ = targetTerm (some l) := by
    have hcoef : (a₀ : ℂ) * fastThetaCoeff g c (.thetaNode c l) =
        ((g.clockRow c l : ℝ) : ℂ) := by
      have hreal : a₀ * (g.clockRow c l / a₀) = g.clockRow c l := by
        calc
          a₀ * (g.clockRow c l / a₀) = (a₀ * a₀⁻¹) * g.clockRow c l := by
            rw [div_eq_mul_inv]
            ring
          _ = g.clockRow c l := by rw [mul_inv_cancel₀ a₀ne, one_mul]
      simpa [fastThetaCoeff, a₀, Complex.ofReal_mul] using congrArg Complex.ofReal hreal
    simp [sourceSlot, sourceFin, targetTerm, label, h, hcoef]

  have hsumOpt : (∑ s : FastSlotIndex g, sourceSlot s) =
      ∑ q : Option (Fin m), targetTerm q := by
    refine Finset.sum_bij_ne_zero (fun s _ _ => label s) ?_ ?_ ?_ ?_
    · intro s hs hne
      exact Finset.mem_univ _
    · intro s₁ hs₁ hn₁ s₂ hs₂ hn₂ heq
      rcases hactive s₁ hn₁ with ⟨l₁, hslot₁, hl₁, hr₁⟩ | ho₁
      · rcases hactive s₂ hn₂ with ⟨l₂, hslot₂, hl₂, hr₂⟩ | ho₂
        · have hl : l₁ = l₂ := by
            have hsome : some l₁ = some l₂ := by simpa [label, hslot₁, hslot₂] using heq
            exact Option.some.inj hsome
          apply Subtype.ext
          rw [hslot₁, hslot₂, hl]
        · simp [label, hslot₁, ho₂] at heq
      · rcases hactive s₂ hn₂ with ⟨l₂, hslot₂, hl₂, hr₂⟩ | ho₂
        · simp [label, ho₁, hslot₂] at heq
        · apply Subtype.ext
          rw [ho₁, ho₂]
    · intro q hq hqne
      cases q with
      | none =>
          let s : FastSlotIndex g := ⟨.thetaOrdinary c, by change True; trivial⟩
          have hlabel : label s = none := by simp [label, s]
          have htermEq : sourceSlot s = targetTerm none := by
            simpa [s] using htermOrd
          exact ⟨s, Finset.mem_univ _, by rw [htermEq]; exact hqne, hlabel⟩
      | some l =>
          have hvalid : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c := by
            by_contra h
            simp [targetTerm, h] at hqne
          let s : FastSlotIndex g :=
            ⟨.thetaNode c l, by
              change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
              exact hvalid⟩
          have hlabel : label s = some l := by simp [label, s]
          have htermEq : sourceSlot s = targetTerm (some l) := by
            simpa [s] using htermNode l hvalid
          exact ⟨s, Finset.mem_univ _, by rw [htermEq]; exact hqne, hlabel⟩
    · intro s hs hne
      exact hterm s hne
  have htarget : (∑ q : Option (Fin m), targetTerm q) =
      P.flagEvaluation (fun y => y.1 tOrd) +
        ∑ l : Fin m, if h : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c then
          flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
            P.flagEvaluation (fun y => y.1
              (fastSlotEquiv g ⟨.thetaNode c l, by
                change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
                exact h⟩)) else 0 := by
    simp [targetTerm]
  rw [hscaled, hReindex, hsumOpt, htarget]

private theorem smallFlag_clock_block_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => (g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1)) =
        formalClock D (A.clockExpression c) *
          Ring.inverse (formalScale D (g.leadingNode c)) := by
  classical
  let Y := fastChartData A
  let P := smallBasePres g Y ν hν
  let lead := g.leadingNode c
  let invLead := Ring.inverse (formalScale D lead)
  let a₀ : ℝ := g.leadingCoeff c
  let term (l : Fin m) : FlagArray m n b :=
    flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) * formalScale D l * invLead
  let nodeTerm (l : Fin m) : FlagArray m n b :=
    if h : g.clockRow c l ≠ 0 ∧ l ≠ lead then
      flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
        P.flagEvaluation (fun y => y.1
          (fastSlotEquiv g ⟨.thetaNode c l, by
            change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
            exact h⟩))
    else 0
  have hblock : P.flagEvaluation
      (fun y => (a₀ : ℂ) * (1 + smallTheta g c y.1)) =
      flagConstant m (fun _ => (a₀ : ℂ)) +
        P.flagEvaluation (fun y => (a₀ : ℂ) * smallTheta g c y.1) := by
    have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        (a₀ : ℂ) * (1 + smallTheta g c y.1)) =
        fun y => (a₀ : ℂ) + (a₀ : ℂ) * smallTheta g c y.1 := by
      funext y
      ring
    rw [hfun, P.flagEvaluation_add (smallFlag_sa_const P _)
      (smallFlag_sa_mul P (smallFlag_sa_const P _) (smallFlag_sa_theta_raw g Y ν hν c)),
      smallFlag_eval_const]
  have hsum : P.flagEvaluation (fun y => (a₀ : ℂ) * smallTheta g c y.1) =
      P.flagEvaluation (fun y => y.1
        (fastSlotEquiv g ⟨.thetaOrdinary c, by change True; trivial⟩)) +
        ∑ l : Fin m, nodeTerm l := by
    simpa [Y, P, lead, a₀, nodeTerm] using smallFlag_theta_scaled_sum g ν hν c
  have hOrdinary : P.flagEvaluation
      (fun y => y.1 (fastSlotEquiv g ⟨.thetaOrdinary c, by change True; trivial⟩)) =
      flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) * invLead := by
    simpa [P, invLead, fastSlotAt] using smallFlag_thetaOrdinary_eval g ν hν c
  have hnodePoint (l : Fin m) : nodeTerm l = if h : l ≠ lead then term l else 0 := by
    by_cases hlead : l = lead
    · simp [nodeTerm, term, hlead]
    · by_cases hrow : g.clockRow c l = 0
      · simp [nodeTerm, term, hlead, hrow, smallFlag_const_zero]
      · have hnodeEval : P.flagEvaluation (fun y => y.1
            (fastSlotEquiv g ⟨.thetaNode c l, by
              change g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
              exact ⟨hrow, hlead⟩⟩)) =
            formalScale D l * invLead := by
          simpa [P, fastSlotAt, invLead] using smallFlag_thetaNode_eval g ν hν c l ⟨hrow, hlead⟩
        simp [nodeTerm, term, hlead, hrow, hnodeEval]
        ring
  have hfilterSum :
      (∑ l : Fin m, if h : l ≠ lead then term l else 0) =
        ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => l ≠ lead), term l := by
    change (∑ l ∈ (Finset.univ : Finset (Fin m)), if h : l ≠ lead then term l else 0) = _
    rw [Finset.sum_filter]
    rfl
  have hErase : (Finset.univ : Finset (Fin m)).filter (fun l => l ≠ lead) =
      (Finset.univ : Finset (Fin m)).erase lead := by
    ext l
    simp
  have hnodes : (∑ l : Fin m, nodeTerm l) =
      ∑ l ∈ (Finset.univ : Finset (Fin m)).erase lead, term l := by
    calc
      (∑ l : Fin m, nodeTerm l) =
          ∑ l : Fin m, if h : l ≠ lead then term l else 0 := by
            apply Finset.sum_congr rfl
            intro l hl
            exact hnodePoint l
      _ = ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => l ≠ lead), term l := hfilterSum
      _ = ∑ l ∈ (Finset.univ : Finset (Fin m)).erase lead, term l := by rw [hErase]
  have hprimary : formalClock D (A.clockExpression c) =
      (∑ l : Fin m, flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) * formalScale D l) +
        flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) := by
    rw [g.primary_eq c]
    rfl
  have hinvlead : formalScale D lead * invLead = 1 :=
    Ring.mul_inverse_cancel _ (smallFlag_formalScale_unit lead)
  have hleadTerm : term lead = flagConstant m (fun _ => (a₀ : ℂ)) := by
    dsimp [term]
    have hcoeff : g.clockRow c lead = g.leadingCoeff c := rfl
    rw [hcoeff]
    calc
      flagConstant m (fun _ => (a₀ : ℂ)) * formalScale D lead * invLead =
        flagConstant m (fun _ => (a₀ : ℂ)) * (formalScale D lead * invLead) := by ring
      _ = flagConstant m (fun _ => (a₀ : ℂ)) := by rw [hinvlead, mul_one]
  have hsplit : (∑ l : Fin m, term l) =
      term lead + ∑ l ∈ (Finset.univ : Finset (Fin m)).erase lead, term l :=
    (Finset.add_sum_erase (Finset.univ : Finset (Fin m)) term (Finset.mem_univ lead)).symm
  have hformal : formalClock D (A.clockExpression c) * invLead =
      flagConstant m (fun _ => (a₀ : ℂ)) +
        flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) * invLead +
        ∑ l : Fin m, nodeTerm l := by
    calc
      formalClock D (A.clockExpression c) * invLead =
        (∑ l : Fin m, flagConstant m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
          formalScale D l) * invLead +
          flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) * invLead := by
            rw [hprimary, add_mul]
      _ = (∑ l : Fin m, term l) +
          flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) * invLead := by
            rw [Finset.sum_mul]
      _ = flagConstant m (fun _ => (a₀ : ℂ)) +
          flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression c) t : ℝ) : ℂ)) * invLead +
          ∑ l : Fin m, nodeTerm l := by
              rw [hsplit, hleadTerm, ← hnodes]
              ring
  rw [hblock, hsum, hOrdinary, hformal]
  ring

private theorem smallFlag_clock_inverse_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => ((g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1))⁻¹) =
        formalScale D (g.leadingNode c) *
          Ring.inverse (formalClock D (A.clockExpression c)) := by
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let ρ : ℝ := 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
    ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hA : (g.leadingCoeff c : ℂ) ≠ 0 := by
    exact_mod_cast (g.leading_pos c).ne'
  have hfg : ∃ (ρ' : ℝ) (V : Set (ComplexSpace n)), 0 < ρ' ∧ IsOpen V ∧
      complexify b ∈ V ∧ ∀ (y : (Fin P.count → ℂ) × ComplexSpace n),
        y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ' ×ˢ V →
        ((g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1)) *
          ((g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1))⁻¹ = 1 := by
    refine ⟨ρ, Set.univ, hρ, isOpen_univ, Set.mem_univ _, ?_⟩
    intro y hy
    have hyball : y.1 ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) ρ := hy.1
    have hdist : dist y.1 0 < ρ := Metric.mem_ball.mp hyball
    have hy' : ‖y.1‖ < ρ := by
      simpa [dist_eq_norm] using hdist
    have htheta := smallFlag_theta_ne_zero g c (by
      change ‖y.1‖ < 1 / (2 * (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ + 1))
      simpa only [ρ] using hy')
    exact mul_inv_cancel₀ (mul_ne_zero hA htheta)
  have hEval := P.flagEvaluation_inverse
    (smallFlag_sa_mul P (smallFlag_sa_const P (g.leadingCoeff c : ℂ))
      (smallFlag_sa_theta g Y ν hν c))
    (smallFlag_sa_inv_clockBlock g Y ν hν c) hfg
  have hscaleUnit : IsUnit (formalScale D (g.leadingNode c)) :=
    smallFlag_formalScale_unit (g.leadingNode c)
  have hInvScaleUnit : IsUnit (Ring.inverse (formalScale D (g.leadingNode c))) :=
    IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _ hscaleUnit)
  calc
    P.flagEvaluation
        (fun y => ((g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1))⁻¹) =
      Ring.inverse (P.flagEvaluation
        (fun y => (g.leadingCoeff c : ℂ) * (1 + smallTheta g c y.1))) := hEval
    _ = Ring.inverse (formalClock D (A.clockExpression c) *
        Ring.inverse (formalScale D (g.leadingNode c))) := by
          rw [smallFlag_clock_block_eval g ν hν c]
    _ = formalScale D (g.leadingNode c) *
        Ring.inverse (formalClock D (A.clockExpression c)) := by
          rw [Ring.inverse_mul (Or.inr hInvScaleUnit), Ring.inverse_inverse hscaleUnit]

private theorem smallFlag_theta_eval_scaled {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => 1 + smallTheta g c y.1) =
        flagConstant m (fun _ => ((g.leadingCoeff c : ℝ)⁻¹ : ℂ)) *
          (formalClock D (A.clockExpression c) *
            Ring.inverse (formalScale D (g.leadingNode c))) := by
  let Y := fastChartData A
  let P := smallBasePres g Y ν hν
  let a : ℂ := (g.leadingCoeff c : ℂ)
  change P.flagEvaluation
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + smallTheta g c y.1) = _
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (g.leading_pos c).ne'
  have haInv : a⁻¹ = ((g.leadingCoeff c : ℝ)⁻¹ : ℂ) := by
    dsimp [a]
  have hunit : IsUnit (flagConstant (b := b) m (fun _ => a)) :=
    smallFlag_const_scalar_unit a ha
  have hmulRaw := smallFlag_eval_mul_const P a (smallFlag_sa_theta g Y ν hν c)
  have hmul : P.flagEvaluation
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        a * (1 + smallTheta g c y.1)) =
      flagConstant m (fun _ => a) *
        P.flagEvaluation (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          1 + smallTheta g c y.1) := by
    simpa [P, smallBasePres] using hmulRaw
  have hclockBlock : P.flagEvaluation
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        a * (1 + smallTheta g c y.1)) =
      formalClock D (A.clockExpression c) *
        Ring.inverse (formalScale D (g.leadingNode c)) := by
    exact smallFlag_clock_block_eval g ν hν c
  calc
    P.flagEvaluation (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + smallTheta g c y.1) =
        Ring.inverse (flagConstant m (fun _ => a)) *
          flagConstant m (fun _ => a) *
            P.flagEvaluation (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
              1 + smallTheta g c y.1) := by
              rw [Ring.inverse_mul_cancel _ hunit, one_mul]
    _ = Ring.inverse (flagConstant m (fun _ => a)) *
          (flagConstant m (fun _ => a) *
            P.flagEvaluation (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
              1 + smallTheta g c y.1)) := by
              rw [mul_assoc]
    _ = Ring.inverse (flagConstant m (fun _ => a)) *
          P.flagEvaluation (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
            a * (1 + smallTheta g c y.1)) := by
            rw [hmul]
    _ = flagConstant m (fun _ => ((g.leadingCoeff c : ℝ)⁻¹ : ℂ)) *
          (formalClock D (A.clockExpression c) *
            Ring.inverse (formalScale D (g.leadingNode c))) := by
            rw [smallFlag_const_scalar_inverse a ha, hclockBlock, haInv]

private theorem smallFlag_theta_inverse_eval_scaled {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => (1 + smallTheta g c y.1)⁻¹) =
        flagConstant m (fun _ => (g.leadingCoeff c : ℂ)) *
          (formalScale D (g.leadingNode c) *
            Ring.inverse (formalClock D (A.clockExpression c))) := by
  let Y := fastChartData A
  let P := smallBasePres g Y ν hν
  let a : ℂ := (g.leadingCoeff c : ℂ)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (g.leading_pos c).ne'
  have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      a * ((a * (1 + smallTheta g c y.1))⁻¹)) =
      fun y => (1 + smallTheta g c y.1)⁻¹ := by
    funext y
    simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, ha]
  calc
    P.flagEvaluation (fun y => (1 + smallTheta g c y.1)⁻¹) =
      P.flagEvaluation (fun y => a * ((a * (1 + smallTheta g c y.1))⁻¹)) := by
        rw [hfun]
    _ = flagConstant m (fun _ => a) *
        P.flagEvaluation (fun y => (a * (1 + smallTheta g c y.1))⁻¹) :=
          smallFlag_eval_mul_const P a (smallFlag_sa_inv_clockBlock g Y ν hν c)
    _ = flagConstant m (fun _ => (g.leadingCoeff c : ℂ)) *
        (formalScale D (g.leadingNode c) *
          Ring.inverse (formalClock D (A.clockExpression c))) := by
          rw [smallFlag_clock_inverse_eval g ν hν c]

private theorem smallFlag_inverseRatio_eval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
      (fun y => smallInverseRatio g (fastExtension D) y) =
        formalClock D (A.clockExpression 1) *
          Ring.inverse (formalClock D (A.clockExpression 0)) := by
  classical
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let a0 : ℂ := (g.leadingCoeff 0 : ℂ)
  let a1 : ℂ := (g.leadingCoeff 1 : ℂ)
  let δ : Space n → ℝ := fun t => D.background t (g.leadingNode 0) -
    D.background t (g.leadingNode 1) - D.background t g.ratioNode
  let C0 : FlagArray m n b := flagConstant m (fun _ => a0)
  let C1Inv : FlagArray m n b := flagConstant m (fun _ => a1⁻¹)
  let Cρ : FlagArray m n b := flagConstant m (fun _ =>
    ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ))
  let Cδ : FlagArray m n b := flagConstant m (fun t => ((Real.exp (δ t) : ℝ) : ℂ))
  have ha0 : a0 ≠ 0 := by dsimp [a0]; exact_mod_cast (g.leading_pos 0).ne'
  have ha1 : a1 ≠ 0 := by dsimp [a1]; exact_mod_cast (g.leading_pos 1).ne'
  have hρ : g.leadingCoeff 0 / g.leadingCoeff 1 ≠ 0 :=
    div_ne_zero (g.leading_pos 0).ne' (g.leading_pos 1).ne'
  have hρC : IsUnit Cρ := by
    dsimp [Cρ]
    exact smallFlag_const_scalar_unit _ (by exact_mod_cast hρ)
  have hbE : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hbY : complexify b ∈ Y.ordinaryDomain := by
    refine ⟨⟨⟨E.ball_domain b hbE, (Y.clock 0).ball_domain b hbE⟩,
      (Y.clock 1).ball_domain b hbE⟩, Set.mem_iInter.2 ?_⟩
    intro j
    exact (Y.bounded j).ball_domain b hbE
  have hratioUnitGerm : flagConstant (b := b) m
      (fun t => g.ratioUnit E (complexify t)) = Cρ * Cδ := by
    rw [smallFlag_ratioUnit_germ g]
  have hunitInvEval : P.flagEvaluation (fun y => (g.ratioUnit E y.2)⁻¹) =
      Ring.inverse (Cρ * Cδ) := by
    calc
      P.flagEvaluation (fun y => (g.ratioUnit E y.2)⁻¹) =
        Ring.inverse (flagConstant m (fun t => g.ratioUnit E (complexify t))) := by
          simpa [P, Y, E] using smallFlag_eval_ratioUnit_inverse g ν hν
      _ = Ring.inverse (Cρ * Cδ) := by rw [hratioUnitGerm]
  have hbg0 : AnalyticAt ℝ (fun t : Space n => D.background t (g.leadingNode 0)) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) (g.leadingNode 0)
  have hbg1 : AnalyticAt ℝ (fun t : Space n => D.background t (g.leadingNode 1)) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) (g.leadingNode 1)
  have hbgk : AnalyticAt ℝ (fun t : Space n => D.background t g.ratioNode) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) g.ratioNode
  have hδ : AnalyticAt ℝ δ b := by
    dsimp [δ]
    exact (hbg0.sub hbg1).sub hbgk
  have hExpMul : Cδ * flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) = 1 := by
    calc
      Cδ * flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) =
        flagConstant m (fun t => ((Real.exp (δ t + -δ t) : ℝ) : ℂ)) := by
          dsimp [Cδ]
          exact (smallFlag_const_exp_add hδ hδ.neg).symm
      _ = flagConstant m (fun _ => (1 : ℂ)) := by
        apply smallFlag_const_congr
        exact Filter.Eventually.of_forall fun t => by simp
      _ = 1 := smallFlag_const_one
  have hExpUnit : IsUnit Cδ := IsUnit.of_mul_eq_one _ hExpMul
  have hUnitInvEval' : P.flagEvaluation (fun y => (g.ratioUnit E y.2)⁻¹) =
      Ring.inverse Cρ * flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) := by
    calc
      P.flagEvaluation (fun y => (g.ratioUnit E y.2)⁻¹) = Ring.inverse (Cρ * Cδ) := hunitInvEval
      _ = Ring.inverse Cρ * Ring.inverse Cδ := by
        rw [Ring.inverse_mul (Or.inr hExpUnit)]
        ring
      _ = Ring.inverse Cρ * flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) := by
        rw [smallFlag_const_exp_inverse hδ]
  have hC1Inv : Ring.inverse (flagConstant m (fun _ => a1)) = C1Inv := by
    dsimp [C1Inv]
    exact smallFlag_const_scalar_inverse a1 ha1
  have hC1Cast : a1⁻¹ = ((g.leadingCoeff 1 : ℝ)⁻¹ : ℂ) := by
    dsimp [a1]
  have hCρ : Cρ = C0 * Ring.inverse (flagConstant m (fun _ => a1)) := by
    have hmul : Cρ = C0 * C1Inv := by
      dsimp [Cρ, C0, C1Inv, a0, a1]
      calc
        flagConstant m (fun _ => ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ)) =
          flagConstant m (fun _ => ((g.leadingCoeff 0 : ℝ) : ℂ) *
            (((g.leadingCoeff 1 : ℝ) : ℂ)⁻¹)) := by
              apply smallFlag_const_congr
              exact Filter.Eventually.of_forall fun x => by
                change ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) =
                  ((g.leadingCoeff 0 : ℝ) : ℂ) * (((g.leadingCoeff 1 : ℝ) : ℂ)⁻¹)
                exact_mod_cast (show g.leadingCoeff 0 / g.leadingCoeff 1 =
                  g.leadingCoeff 0 * (g.leadingCoeff 1)⁻¹ by rw [div_eq_mul_inv])
        _ = _ := smallFlag_const_mul analyticAt_const analyticAt_const
    rw [hmul, hC1Inv]
  have hscaledTheta1 : P.flagEvaluation (fun y => 1 + smallTheta g 1 y.1) =
      flagConstant m (fun _ => a1⁻¹) *
        (formalClock D (A.clockExpression 1) *
          Ring.inverse (formalScale D (g.leadingNode 1))) := by
    simpa [P, Y, a1] using smallFlag_theta_eval_scaled g ν hν 1
  have hscaledTheta0Inv : P.flagEvaluation (fun y => (1 + smallTheta g 0 y.1)⁻¹) =
      C0 * (formalScale D (g.leadingNode 0) *
        Ring.inverse (formalClock D (A.clockExpression 0))) := by
    simpa [P, Y, a0, C0] using smallFlag_theta_inverse_eval_scaled g ν hν 0
  have hslot : P.flagEvaluation (fun y => fastSlotAt g y.1 .inverse trivial) =
      Ring.inverse (formalScale D g.ratioNode) := by
    simpa [P, Y] using smallFlag_inverseSlot_eval g ν hν
  have hfactorization :
      (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInverseRatio g E y) =
      (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        (fastSlotAt g y.1 .inverse trivial * (1 + smallTheta g 1 y.1)) *
          ((g.ratioUnit E y.2)⁻¹ * (1 + smallTheta g 0 y.1)⁻¹)) := by
    funext y
    change (y.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t) /
          ((fastPoleRatio g E).unit y.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t))) = _
    have hden : ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t =
        smallTheta g 1 y.1 := by
      change ∑ t, fastThetaCoeff g (otherMixedClock 0)
        ((fastSlotEquiv g).symm t).1 * y.1 t = _
      simp [smallTheta, otherMixedClock]
    have hnum : ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t =
        smallTheta g 0 y.1 := by
      change ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t = _
      rfl
    rw [hden, hnum]
    change (fastSlotAt g y.1 .inverse trivial * (1 + smallTheta g 1 y.1)) /
      (g.ratioUnit E y.2 * (1 + smallTheta g 0 y.1)) = _
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
  have hunitSA : P.SmallAnalytic (fun y => (g.ratioUnit E y.2)⁻¹) := by
    exact smallFlag_sa_ordinary P (fun w => (g.ratioUnit E w)⁻¹)
      (isOpen_mixedChartData_ordinaryDomain Y) hbY
      ((smallFlag_ratioUnit_analytic g Y).inv fun w hw => smallFlag_ratioUnit_ne g w)
  have hslotSA : P.SmallAnalytic (fun y => fastSlotAt g y.1 .inverse trivial) := by
    change P.SmallAnalytic (fun y => y.1 (fastSlotEquiv g ⟨.inverse, by change True; trivial⟩))
    exact smallFlag_sa_coord P (fastSlotEquiv g ⟨.inverse, by change True; trivial⟩)
  have hprodEval : P.flagEvaluation
      (fun y => (fastSlotAt g y.1 .inverse trivial * (1 + smallTheta g 1 y.1)) *
        ((g.ratioUnit E y.2)⁻¹ * (1 + smallTheta g 0 y.1)⁻¹)) =
      (P.flagEvaluation (fun y => fastSlotAt g y.1 .inverse trivial) *
        P.flagEvaluation (fun y => 1 + smallTheta g 1 y.1)) *
      (P.flagEvaluation (fun y => (g.ratioUnit E y.2)⁻¹) *
        P.flagEvaluation (fun y => (1 + smallTheta g 0 y.1)⁻¹)) := by
    rw [P.flagEvaluation_mul
      (smallFlag_sa_mul P hslotSA (smallFlag_sa_theta g Y ν hν 1))
      (smallFlag_sa_mul P hunitSA (smallFlag_sa_inv_one_add_theta g Y ν hν 0)),
      P.flagEvaluation_mul hslotSA (smallFlag_sa_theta g Y ν hν 1),
      P.flagEvaluation_mul hunitSA (smallFlag_sa_inv_one_add_theta g Y ν hν 0)]
  have hEval : P.flagEvaluation (fun y => smallInverseRatio g E y) =
      (Ring.inverse (formalScale D g.ratioNode) *
        (flagConstant m (fun _ => a1⁻¹) *
          (formalClock D (A.clockExpression 1) *
            Ring.inverse (formalScale D (g.leadingNode 1))))) *
        (Ring.inverse Cρ * flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ))) *
        (C0 * (formalScale D (g.leadingNode 0) *
          Ring.inverse (formalClock D (A.clockExpression 0)))) := by
    rw [hfactorization, hprodEval, hslot, hscaledTheta1, hUnitInvEval', hscaledTheta0Inv]
    ring
  have hscaleTie : formalScale D (g.leadingNode 0) =
      formalScale D (g.leadingNode 1) * formalScale D g.ratioNode * Cδ := by
    simpa [δ, Cδ] using smallFlag_formalScale_log_tie g
  have hCρ' : Cρ = C0 * Ring.inverse (flagConstant m (fun _ => a1)) := hCρ
  have hscalarCancel :
      flagConstant m (fun _ => a1⁻¹) * Ring.inverse Cρ * C0 = 1 := by
    calc
      flagConstant m (fun _ => a1⁻¹) * Ring.inverse Cρ * C0 =
        C0 * Ring.inverse (flagConstant m (fun _ => a1)) * Ring.inverse Cρ := by
          rw [hC1Inv]
          ring
      _ = Cρ * Ring.inverse Cρ := by rw [← hCρ']
      _ = 1 := Ring.mul_inverse_cancel _ hρC
  have hscaleCancel :
      Ring.inverse (formalScale D g.ratioNode) *
        Ring.inverse (formalScale D (g.leadingNode 1)) *
          (formalScale D (g.leadingNode 1) * formalScale D g.ratioNode) = 1 := by
    have h0 := Ring.inverse_mul_cancel (formalScale D (g.leadingNode 1))
      (smallFlag_formalScale_unit (g.leadingNode 1))
    have hk := Ring.inverse_mul_cancel (formalScale D g.ratioNode)
      (smallFlag_formalScale_unit g.ratioNode)
    calc
      _ = (Ring.inverse (formalScale D (g.leadingNode 1)) * formalScale D (g.leadingNode 1)) *
          (Ring.inverse (formalScale D g.ratioNode) * formalScale D g.ratioNode) := by ring
      _ = 1 := by rw [h0, hk]; ring
  have hInvExp : Ring.inverse Cδ = flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) :=
    smallFlag_const_exp_inverse hδ
  have hExpCancel : flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) * Cδ = 1 := by
    rw [← hInvExp]
    exact Ring.inverse_mul_cancel Cδ hExpUnit
  calc
    P.flagEvaluation (fun y => smallInverseRatio g E y) =
      formalClock D (A.clockExpression 1) * Ring.inverse (formalClock D (A.clockExpression 0)) := by
        rw [hEval, hscaleTie]
        calc
          (Ring.inverse (formalScale D g.ratioNode) *
              (flagConstant m (fun _ => a1⁻¹) *
                (formalClock D (A.clockExpression 1) *
                  Ring.inverse (formalScale D (g.leadingNode 1))))) *
              (Ring.inverse Cρ * flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ))) *
              (C0 * (formalScale D (g.leadingNode 1) * formalScale D g.ratioNode * Cδ *
                Ring.inverse (formalClock D (A.clockExpression 0)))) =
            (formalClock D (A.clockExpression 1) *
              Ring.inverse (formalClock D (A.clockExpression 0))) *
              (Ring.inverse (formalScale D g.ratioNode) *
                Ring.inverse (formalScale D (g.leadingNode 1)) *
                  (formalScale D (g.leadingNode 1) * formalScale D g.ratioNode)) *
              (flagConstant m (fun _ => a1⁻¹) * Ring.inverse Cρ * C0) *
              (flagConstant m (fun t => ((Real.exp (-δ t) : ℝ) : ℂ)) * Cδ) := by ring
          _ = formalClock D (A.clockExpression 1) *
              Ring.inverse (formalClock D (A.clockExpression 0)) := by
                rw [hscaleCancel, hscalarCancel, hExpCancel]
                ring

/- Proof sketch. Source: `08-mixed.tex:105–127` (clocks `P = a_P Z_i (1 + θ_P)`, `R = a_R Z_n (1 + θ_R)`, `C = P / R`),
`:529–538,691–705` (the charge argument and the slow exponential); `07-regular.tex:433–509`. As `fast_flagEvaluation`
(FastFlagEvaluation.lean) and `layer_flagEvaluation` (OneRateLayers/Pending/LayerEvaluation.lean:1298), with the small slots
(`smallSlotExponent`, `smallSlotFactor`, SmallSlotDefs.lean): dominant clock `0` (`L`), other clock `1` (`W`),
`ω := smallOmega S`, `P := smallLeadPower S ν`, `σ := mixedSmallSlopeShift S ν`. (1) `flagEvaluation_coordinate` for the
shift slot. (2) The charge slot (`ν ≠ 0`) has exponent `ν • clockRow 0 - P • F_{lead 0} - (σ ω) • clockRow 1` and factor
`exp (P B_{lead 0} - ν R_0 + σ ω R_1)`: `formalDecayRate L ν * formalScale (lead 0) ^ P * formalDecayRate W (-(σ ω))`.
(3) `a_0 (1 + θ_0)`: `flagEvaluation_add/_mul/_coordinate/_ordinary` (`thetaNode 0 l = Z_l / Z_{lead 0}`,
`thetaOrdinary 0 = R_0 / Z_{lead 0}`). (4) `leadInverse c = Ring.inverse (formalScale (lead c))` by `_coordinate`.
(5) `flagEvaluation_inverse` for `(a_1 (1 + θ_1))⁻¹`. (6) `smallInverseRatio = y_inv (1 + θ_W) / (unit (1 + θ_L))` with
`g.log_row_tie` (`formalScale (lead 0) = formalScale (lead 1) * formalScale k * e^{B_0 - B_1 - B_k}`). (7) As conjunct 6 of
`fast_flagEvaluation`. -/
/-- The flag evaluations of the small-damping small arguments are the formal arrays `e^{-ωW}`,
`e^{-νL} Z_lead^P e^{σωW}`, `L / Z_{lead L}`, `1 / Z_{lead c}`, `Z_{lead W} / W` and `W / L`; an analytic function of the
coefficient point evaluates to the germ of its value at the bounded arguments.
Source: `08-mixed.tex:105–127,529–538,691–705`; `07-regular.tex:433–509`. -/
theorem small_flagEvaluation {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (hν : 0 ≤ ν) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation (fun y => fastSlotAt g y.1 .shift trivial) =
      formalDecayRate D (A.clockExpression 1) (smallOmega S : ℝ) ∧
    (ν ≠ 0 → (smallBasePres g (fastChartData A) ν hν).flagEvaluation (fun y => fastSlotAt g y.1 .charge trivial) =
      formalDecayRate D (A.clockExpression 0) ν * formalScale D (g.leadingNode 0) ^ smallLeadPower S ν *
        formalDecayRate D (A.clockExpression 1) (-((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)))) ∧
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => (g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 y.1)) =
      formalClock D (A.clockExpression 0) * Ring.inverse (formalScale D (g.leadingNode 0)) ∧
    (∀ c : Fin 2, (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => fastSlotAt g y.1 (.leadInverse c) trivial) = Ring.inverse (formalScale D (g.leadingNode c))) ∧
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => ((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 y.1))⁻¹) =
      formalScale D (g.leadingNode 1) * Ring.inverse (formalClock D (A.clockExpression 1)) ∧
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation (fun y => smallInverseRatio g (fastExtension D) y) =
      formalClock D (A.clockExpression 1) * Ring.inverse (formalClock D (A.clockExpression 0)) ∧
    ∀ f : MixedCoefficientPoint S → ℂ,
      AnalyticAt ℂ f (fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))) →
      (smallBasePres g (fastChartData A) ν hν).flagEvaluation
          (fun y => f (fastCoefficientPoint (fastChartData A) y.2)) =
        flagConstant m fun t => f (mixedKernelPoint C (A.boundedArguments t)) := by
  classical
  refine ⟨smallFlag_shift_eval g ν hν, ?_⟩
  refine ⟨?_, ?_⟩
  · intro hν0
    exact smallFlag_charge_eval g ν hν hν0
  · refine ⟨smallFlag_clock_block_eval g ν hν 0, ?_⟩
    refine ⟨?_, ?_⟩
    · intro c
      exact smallFlag_leadInverse_eval g ν hν c
    · refine ⟨smallFlag_clock_inverse_eval g ν hν 1, ?_⟩
      refine ⟨smallFlag_inverseRatio_eval g ν hν, ?_⟩
      intro f hf
      exact smallFlag_eval_coefficient g ν hν f hf

end Hilbert16.MixedLayers
