import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.FlagEvaluationSeries
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.CoefficientProduct
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PolynomialCoefficient
import Hilbert16.OneRateLayers.Pending.SeriesCoefficient
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Germ and flag-evaluation algebra for the terminal identity

Germs at the base point of finite sums and products of real-analytic functions, constant
arrays and shift monomials, the closure of small analyticity under the ring operations, the
flag evaluation of finite sums, products, powers and of functions of the ordinary inputs, its
coefficients as finite sums over exponent fibres, and the order of a function in a set of small
arguments (vanishing of its Taylor coefficients of low degree in those arguments), which kills
the coefficients of a flag evaluation at exponents whose fibre has low degree.
Source: `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-! ### Germs at the base point -/

theorem teGerm_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[𝓝 b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

theorem teGerm_add {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

theorem teGerm_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

theorem teGerm_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

theorem teGerm_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  classical
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

theorem teGerm_eq_zero_of_eventually {g : Space n → ℂ} (h : ∀ᶠ t in 𝓝 b, g t = 0) :
    ordinaryGermAt b g = 0 := by
  rw [teGerm_congr (g₂ := fun _ => (0 : ℂ)) h]
  exact teGerm_zero

theorem teGerm_sum {ι : Type*} (s : Finset ι) {g : ι → Space n → ℂ}
    (hg : ∀ i ∈ s, AnalyticAt ℝ (g i) b) :
    ordinaryGermAt b (fun t => ∑ i ∈ s, g i t) = ∑ i ∈ s, ordinaryGermAt b (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (teGerm_zero (b := b))
  | insert a s ha ih =>
    have hs : AnalyticAt ℝ (fun t => ∑ i ∈ s, g i t) b :=
      Finset.analyticAt_fun_sum _ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
      funext t
      rw [Finset.sum_insert ha]
    rw [hfun, teGerm_add (hg a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem teGerm_prod {ι : Type*} (s : Finset ι) {g : ι → Space n → ℂ}
    (hg : ∀ i ∈ s, AnalyticAt ℝ (g i) b) :
    ordinaryGermAt b (fun t => ∏ i ∈ s, g i t) = ∏ i ∈ s, ordinaryGermAt b (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (teGerm_one (b := b))
  | insert a s ha ih =>
    have hs : AnalyticAt ℝ (fun t => ∏ i ∈ s, g i t) b :=
      Finset.analyticAt_fun_prod _ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t => ∏ i ∈ insert a s, g i t) = fun t => g a t * ∏ i ∈ s, g i t := by
      funext t
      rw [Finset.prod_insert ha]
    rw [hfun, teGerm_mul (hg a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.prod_insert ha]

theorem teGerm_pow {g : Space n → ℂ} (hg : AnalyticAt ℝ g b) (j : ℕ) :
    ordinaryGermAt b (fun t => g t ^ j) = ordinaryGermAt b g ^ j := by
  induction j with
  | zero => simpa using (teGerm_one (b := b))
  | succ j ih =>
    have hfun : (fun t => g t ^ (j + 1)) = fun t => g t ^ j * g t := by
      funext t
      rw [pow_succ]
    rw [hfun, teGerm_mul (g₁ := fun t => g t ^ j) (hg.pow j) hg, ih, pow_succ]

theorem teComplexify_continuous : Continuous fun t : Space n => complexify t := by
  unfold complexify
  exact continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

theorem teComplexify_eventually {W : Set (ComplexSpace n)} (hW : IsOpen W)
    (hbW : complexify b ∈ W) : ∀ᶠ t in 𝓝 b, complexify t ∈ W :=
  (hW.preimage teComplexify_continuous).mem_nhds hbW

/-- The complexification `t ↦ complexify t` as a real continuous linear map. -/
def teComplexifyCLM (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

theorem teComplexifyCLM_apply (t : Space n) : teComplexifyCLM n t = complexify t := by
  funext j
  simp [teComplexifyCLM, complexify]

/-- A holomorphic function read at complexified real points is real analytic. -/
theorem teAnalyticAt_comp_complexify {h : ComplexSpace n → ℂ} {t : Space n}
    (hh : AnalyticAt ℂ h (complexify t)) : AnalyticAt ℝ (fun s : Space n => h (complexify s)) t := by
  have h1 : AnalyticAt ℝ h (teComplexifyCLM n t) := by
    rw [teComplexifyCLM_apply]
    exact hh.restrictScalars
  have h2 := h1.comp ((teComplexifyCLM n).analyticAt t)
  refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
  simp [Function.comp, teComplexifyCLM_apply]

/-! ### Constant arrays and shift monomials -/

theorem teConst_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[𝓝 b] g₂) :
    flagConstant (b := b) m g₁ = flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [teGerm_congr h]

theorem teConst_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m (fun t => g₁ t * g₂ t) =
      flagConstant (b := b) m g₁ * flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [teGerm_mul h₁ h₂, map_mul]

theorem teConst_add {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m (fun t => g₁ t + g₂ t) =
      flagConstant (b := b) m g₁ + flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [teGerm_add h₁ h₂, map_add]

theorem teConst_one : flagConstant (b := b) m (fun _ => (1 : ℂ)) = (1 : FlagArray m n b) := by
  unfold flagConstant
  rw [teGerm_one, map_one]

theorem teConst_zero : flagConstant (b := b) m (fun _ => (0 : ℂ)) = (0 : FlagArray m n b) := by
  unfold flagConstant
  rw [teGerm_zero, map_zero]

theorem teExp_add (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
    change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
    exact Subsingleton.elim _ _
  | succ m ih =>
    have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
      funext i
      rfl
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [← toLex_add]
    apply toLex.injective
    simp [htail, ih]

theorem teExp_sub (x y : Space m) :
    exponentOfCoordinates m (x - y) = exponentOfCoordinates m x - exponentOfCoordinates m y := by
  rw [eq_sub_iff_add_eq, ← teExp_add, sub_add_cancel]

theorem teExp_sum {ι : Type*} (s : Finset ι) (x : ι → Space m) :
    exponentOfCoordinates m (∑ i ∈ s, x i) = ∑ i ∈ s, exponentOfCoordinates m (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponentOfCoordinates_zero m
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, teExp_add, ih]

theorem teExp_nsmul (j : ℕ) (x : Space m) :
    exponentOfCoordinates m (j • x) = j • exponentOfCoordinates m x := by
  induction j with
  | zero => simpa using exponentOfCoordinates_zero m
  | succ j ih => rw [succ_nsmul, succ_nsmul, teExp_add, ih]

theorem teMono_mul (x y : Space m) :
    flagMonomial (b := b) m x * flagMonomial (b := b) m y = flagMonomial (b := b) m (x + y) := by
  unfold flagMonomial
  rw [teExp_add, CoefficientArray.monomial_mul]

theorem teMono_zero : flagMonomial (b := b) m (0 : Space m) = 1 := by
  unfold flagMonomial
  rw [exponentOfCoordinates_zero]
  exact CoefficientArray.monomial_zero

theorem teMono_pow (x : Space m) (j : ℕ) :
    flagMonomial (b := b) m x ^ j = flagMonomial (b := b) m ((j : ℝ) • x) := by
  induction j with
  | zero => simp [teMono_zero]
  | succ j ih =>
    rw [pow_succ, ih, teMono_mul]
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem teMono_sum {ι : Type*} (s : Finset ι) (x : ι → Space m) :
    ∏ i ∈ s, flagMonomial (b := b) m (x i) = flagMonomial (b := b) m (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [teMono_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, teMono_mul]

/-- The coefficient of a constant times a shift monomial times an array. -/
theorem teCoeff_const_mono_mul (c : Space n → ℂ) (ν₀ ν : Space m) (A : FlagArray m n b) :
    (flagConstant m c * flagMonomial m ν₀ * A).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b c * A.coeff (exponentOfCoordinates m (ν - ν₀)) := by
  unfold flagConstant flagMonomial CoefficientArray.monomial
  rw [mul_assoc, ← CoefficientArray.single_zero_exponent, CoefficientArray.coeff_single_mul,
    sub_zero, CoefficientArray.coeff_single_mul, one_mul, teExp_sub]

/-! ### Small analyticity -/

theorem teSA_const (P : FlagPresentation E) (c : ℂ) : P.SmallAnalytic (fun _ => c) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun _ _ => analyticAt_const⟩

theorem teSA_coord (P : FlagPresentation E) (t : Fin P.count) :
    P.SmallAnalytic (fun y => y.1 t) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _,
    fun _ _ => analyticAt_pi_iff.mp analyticAt_fst t⟩

theorem teSA_ordinary (P : FlagPresentation E) (h : ComplexSpace n → ℂ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) (hb : complexify b ∈ V) (hh : AnalyticOnNhd ℂ h V) :
    P.SmallAnalytic (fun y => h y.2) :=
  ⟨1, V, one_pos, hV, hb, fun y hy => (hh y.2 hy.2).comp analyticAt_snd⟩

theorem teSA_join (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V) := by
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hb₁, hf'⟩ := hf
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hb₂, hg'⟩ := hg
  refine ⟨min ρ₁ ρ₂, V₁ ∩ V₂, lt_min hρ₁ hρ₂, hV₁.inter hV₂, ⟨hb₁, hb₂⟩, ?_, ?_⟩
  · exact hf'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      Set.inter_subset_left)
  · exact hg'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _))
      Set.inter_subset_right)

theorem teSA_add (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y + g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := teSA_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).add (hg' y hy)⟩

theorem teSA_mul (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y * g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := teSA_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).mul (hg' y hy)⟩

theorem teSA_sum (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.SmallAnalytic (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using teSA_const P 0
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact teSA_add P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem teSA_prod (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.SmallAnalytic (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using teSA_const P 1
  | insert a s ha ih =>
    have hprod : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y
      rw [Finset.prod_insert ha]
    rw [hprod]
    exact teSA_mul P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem teSA_pow (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (j : ℕ) : P.SmallAnalytic (fun y => f y ^ j) := by
  have h := teSA_prod P (Finset.range j) (f := fun _ => f) (fun _ _ => hf)
  simpa [Finset.prod_const, Finset.card_range] using h

/-- A function analytic on an open set containing the zero small arguments over the
complexified base point is small analytic. -/
theorem teSA_of_open (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hU : IsOpen U)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ U) (hf : AnalyticOnNhd ℂ f U) :
    P.SmallAnalytic f := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ h0
  refine ⟨r, Metric.ball (complexify b) r, hr, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro y hy
  apply hf y
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (by simpa using hy.1) hy.2

/-! ### Taylor coefficients -/

theorem teTaylor_order_zero {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : smallTaylorCoeff f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  have key : ∀ (k : ℕ), k = 0 → ∀ v : Fin k → (Fin p → ℂ) × ComplexSpace n,
      iteratedFDeriv ℂ k f y v = f y := by
    intro k hk v
    subst hk
    exact iteratedFDeriv_zero_apply v
  unfold smallTaylorCoeff
  rw [key _ hlen]
  simp

theorem teTaylor_add {p : ℕ} (f g : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ)
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    smallTaylorCoeff (fun z => f z + g z) y β = smallTaylorCoeff f y β + smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  rw [show (fun z => f z + g z) = f + g from rfl,
    iteratedFDeriv_add_apply (i := (multiIndexList β).length) hf.contDiffAt hg.contDiffAt,
    ← add_div]
  rfl

theorem teTaylor_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin p → ℂ) × ComplexSpace n → ℂ) (y : (Fin p → ℂ) × ComplexSpace n)
    (β : Fin p → ℕ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) y) :
    smallTaylorCoeff (fun z => ∑ i ∈ s, f i z) y β = ∑ i ∈ s, smallTaylorCoeff (f i) y β := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold smallTaylorCoeff
    rw [iteratedFDeriv_fun_zero]
    simp
  | insert a s ha ih =>
    have hs : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) y :=
      Finset.analyticAt_fun_sum _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      funext z
      rw [Finset.sum_insert ha]
    rw [hfun, teTaylor_add _ _ y β (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem teTaylor_analytic {p : ℕ} {s : ℝ} {W : Set (ComplexSpace n)}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hs : 0 < s)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s ×ˢ W)) (hbW : complexify b ∈ W)
    (β : Fin p → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) b := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length f) (0, complexify b) :=
    (hf.iteratedFDeriv (multiIndexList β).length) (0, complexify b)
      ⟨Metric.mem_ball_self hs, hbW⟩
  have hL : AnalyticAt ℂ (fun z => smallTaylorCoeff f z β) (0, complexify b) :=
    (((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (multiIndexList β).length =>
        (Fin p → ℂ) × ComplexSpace n) ℂ
        (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ),
          (0 : ComplexSpace n)))).analyticAt _).comp hD).div_const
  let Φ : Space n →L[ℝ] (Fin p → ℂ) × ComplexSpace n :=
    (ContinuousLinearMap.inr ℝ (Fin p → ℂ) (ComplexSpace n)).comp (teComplexifyCLM n)
  have hΦ : ∀ t : Space n, Φ t = (0, complexify t) := by
    intro t
    refine Prod.ext rfl ?_
    simp [Φ, teComplexifyCLM_apply]
  have hΦb : AnalyticAt ℝ (fun z => smallTaylorCoeff f z β) (Φ b) := by
    rw [hΦ b]
    exact hL.restrictScalars
  have key : (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) =
      (fun z => smallTaylorCoeff f z β) ∘ Φ := by
    funext t
    rw [Function.comp_apply, hΦ t]
  rw [key]
  exact hΦb.comp (Φ.analyticAt b)

/-- Taylor coefficients at a point depend only on the function near the point. -/
theorem teTaylor_congr {p : ℕ} {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y : (Fin p → ℂ) × ComplexSpace n} (h : f =ᶠ[𝓝 y] g) (β : Fin p → ℕ) :
    smallTaylorCoeff f y β = smallTaylorCoeff g y β := by
  have hit := (Filter.EventuallyEq.iteratedFDeriv ℂ h (multiIndexList β).length).eq_of_nhds
  unfold smallTaylorCoeff
  rw [hit]

/-! ### Products of Taylor coefficients -/

private def teAntidiagonal {p : ℕ} (β : Fin p → ℕ) : Finset ((Fin p → ℕ) × (Fin p → ℕ)) :=
  (Fintype.piFinset fun t => Finset.range (β t + 1)).image fun x => (x, fun t => β t - x t)

private theorem mem_teAntidiagonal {p : ℕ} {β : Fin p → ℕ}
    {x : (Fin p → ℕ) × (Fin p → ℕ)} : x ∈ teAntidiagonal β ↔ x.1 + x.2 = β := by
  unfold teAntidiagonal
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset] at hy
    rw [← hyx]
    funext t
    have h := Finset.mem_range.mp (hy t)
    show y t + (β t - y t) = β t
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨x.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro t
      rw [Finset.mem_range]
      have h' : x.1 t + x.2 t = β t := congrFun h t
      omega
    · refine Prod.ext rfl (funext fun t => ?_)
      have h' : x.1 t + x.2 t = β t := congrFun h t
      show β t - x.1 t = x.2 t
      omega

private def teSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem teSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    teSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [teSliceDirs]

private theorem teSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (teSliceDirs (n := n) (i :: w)) = teSliceDirs w := by
  funext r
  change teSliceDirs (n := n) (i :: w) r.succ = teSliceDirs (n := n) w r
  simp [teSliceDirs]

private theorem teProfileJet_slice_eq {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (teSliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [Hilbert16.Blueprint.Elimination.complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (teSliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet rest
      (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (teSliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (teSliceDirs rest)
    have heq : (fun Z : ComplexSpace p => (Z, c)) =
        fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
          ((0 : ComplexSpace p), c) := by
      funext Z
      ext <;> simp [ContinuousLinearMap.inl_apply]
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := teSliceDirs (n := n) (i :: rest))
    rw [teSliceDirs_cons_zero, teSliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- Taylor coefficients in the small arguments are those of the slice at fixed ordinary inputs. -/
theorem teTaylor_slice_eq {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {w : ComplexSpace n} (hw : ((0 : Fin p → ℂ), w) ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v (0, w) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (X, w)) β := by
  have h := teProfileJet_slice_eq hroom hv w (multiIndexList β) hw
  unfold teSliceDirs at h
  rw [smallTaylorCoeff, multiTaylorCoefficient, ← h]
  rfl

/-- The Leibniz rule for Taylor coefficients at zero small arguments. -/
theorem teTaylor_mul {p n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => f y * g y) (0, w) β =
      ∑ x ∈ teAntidiagonal β,
        smallTaylorCoeff f (0, w) x.1 * smallTaylorCoeff g (0, w) x.2 := by
  classical
  have hroom : IsOpen (Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hmem : ((0 : Fin p → ℂ), w) ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, hw⟩
  have hfg : AnalyticOnNhd ℂ (fun y => f y * g y) (Metric.ball 0 ρ ×ˢ V) :=
    fun y hy => (hf y hy).mul (hg y hy)
  have hemb : ∀ X : ComplexSpace p,
      AnalyticAt ℂ (fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) X :=
    fun X => AnalyticAt.prod analyticAt_id analyticAt_const
  have hfs : AnalyticOnNhd ℂ (fun X : ComplexSpace p => f (X, w)) (Metric.ball 0 ρ) := by
    intro X hX
    exact (hf (X, w) ⟨hX, hw⟩).comp
      (f := fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) (hemb X)
  have hgs : AnalyticOnNhd ℂ (fun X : ComplexSpace p => g (X, w)) (Metric.ball 0 ρ) := by
    intro X hX
    exact (hg (X, w) ⟨hX, hw⟩).comp
      (f := fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) (hemb X)
  have hbf : ∀ x, smallTaylorCoeff f (0, w) x =
      multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w)) x :=
    fun x => teTaylor_slice_eq hroom hf hmem x
  have hbg : ∀ x, smallTaylorCoeff g (0, w) x =
      multiTaylorCoefficient (fun X : ComplexSpace p => g (X, w)) x :=
    fun x => teTaylor_slice_eq hroom hg hmem x
  have hLHS : smallTaylorCoeff (fun y => f y * g y) (0, w) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w) * g (X, w)) β :=
    teTaylor_slice_eq hroom hfg hmem β
  have hprod : multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w) * g (X, w)) β =
      (Hilbert16.Blueprint.Elimination.finiteFastPolynomial (∑ i, β i)
          (multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w))) *
        Hilbert16.Blueprint.Elimination.finiteFastPolynomial (∑ i, β i)
          (multiTaylorCoefficient (fun X : ComplexSpace p => g (X, w)))).coeff
        (Finsupp.equivFunOnFinite.symm β) :=
    multiTaylorCoefficient_mul hρ hfs hgs (∑ i, β i) β le_rfl
  rw [hLHS, hprod, MvPolynomial.coeff_mul]
  simp only [hbf, hbg]
  refine Finset.sum_nbij'
    (fun x : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => ((⇑x.1 : Fin p → ℕ), (⇑x.2 : Fin p → ℕ)))
    (fun y : (Fin p → ℕ) × (Fin p → ℕ) =>
      (Finsupp.equivFunOnFinite.symm y.1, Finsupp.equivFunOnFinite.symm y.2))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_teAntidiagonal]; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := congrArg (fun z : Fin p →₀ ℕ => (z : Fin p → ℕ)) hx
    simpa [Finsupp.coe_add] using h
  · intro y hy
    rw [mem_teAntidiagonal] at hy; rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    have hi : y.1 i + y.2 i = β i := congrFun hy i
    simp [hi]
  · intro x _
    simp
  · intro y _
    simp
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hle : ∀ i, x.1 i ≤ β i := by
      intro i
      have h := congrArg (fun z : Fin p →₀ ℕ => z i) hx
      simp at h
      omega
    have hle' : ∀ i, x.2 i ≤ β i := by
      intro i
      have h := congrArg (fun z : Fin p →₀ ℕ => z i) hx
      simp at h
      omega
    have hsum1 : ∑ i, x.1 i ≤ ∑ i, β i := Finset.sum_le_sum fun i _ => hle i
    have hsum2 : ∑ i, x.2 i ≤ ∑ i, β i := Finset.sum_le_sum fun i _ => hle' i
    rw [finiteFastPolynomial_coeff,
      finiteFastPolynomial_coeff, if_pos hsum1, if_pos hsum2]

/-! ### Order in a set of small arguments -/

/-- A function of the small arguments has order at least `N` in the small arguments of `T` at the
ordinary point `w`: its Taylor coefficients at `(0, w)` of degree below `N` in `T` vanish. -/
def SlotOrder {p : ℕ} (T : Finset (Fin p)) (N : ℕ) (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (w : ComplexSpace n) : Prop :=
  ∀ γ : Fin p → ℕ, ∑ t ∈ T, γ t < N → smallTaylorCoeff f (0, w) γ = 0

theorem slotOrder_zero {p : ℕ} (T : Finset (Fin p)) (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (w : ComplexSpace n) : SlotOrder T 0 f w :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem SlotOrder.mono {p : ℕ} {T : Finset (Fin p)} {N N' : ℕ}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} {w : ComplexSpace n} (h : SlotOrder T N f w)
    (hN : N' ≤ N) : SlotOrder T N' f w :=
  fun γ hγ => h γ (lt_of_lt_of_le hγ hN)

theorem slotOrder_coord {p : ℕ} {T : Finset (Fin p)} {t : Fin p} (ht : t ∈ T)
    (w : ComplexSpace n) : SlotOrder T 1 (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) w := by
  intro γ hγ
  have hγt : γ t = 0 := by
    have h0 : ∑ s ∈ T, γ s = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h0) t ht
  have hne : γ ≠ Pi.single t 1 := by
    intro h
    rw [h, Pi.single_eq_same] at hγt
    exact one_ne_zero hγt
  -- the coordinate has the single Taylor coefficient `1` at the unit multi-index
  have hslice : smallTaylorCoeff (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) (0, w) γ =
      multiTaylorCoefficient (fun X : ComplexSpace p => X t) γ :=
    teTaylor_slice_eq (room := Set.univ) isOpen_univ
      (fun y _ => analyticAt_pi_iff.mp analyticAt_fst t) (Set.mem_univ _) γ
  rw [hslice]
  have hpoly := multiTaylorCoefficient_eval (MvPolynomial.X t : MvPolynomial (Fin p) ℂ) γ
  simp only [MvPolynomial.eval_X] at hpoly
  rw [hpoly, MvPolynomial.coeff_X']
  rw [if_neg]
  intro h
  apply hne
  have h2 := congrArg (fun z : Fin p →₀ ℕ => (z : Fin p → ℕ)) h
  simp only [Finsupp.coe_equivFunOnFinite_symm] at h2
  rw [← h2]
  funext s
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem SlotOrder.add {p : ℕ} {T : Finset (Fin p)} {N : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf' : AnalyticAt ℂ f (0, w)) (hg' : AnalyticAt ℂ g (0, w))
    (hf : SlotOrder T N f w) (hg : SlotOrder T N g w) : SlotOrder T N (fun y => f y + g y) w := by
  intro γ hγ
  rw [teTaylor_add f g (0, w) γ hf' hg', hf γ hγ, hg γ hγ, add_zero]

theorem slotOrder_sum {p : ℕ} {T : Finset (Fin p)} {N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin p → ℂ) × ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf' : ∀ i ∈ s, AnalyticAt ℂ (f i) (0, w)) (hf : ∀ i ∈ s, SlotOrder T N (f i) w) :
    SlotOrder T N (fun y => ∑ i ∈ s, f i y) w := by
  intro γ hγ
  rw [teTaylor_sum s f (0, w) γ hf']
  exact Finset.sum_eq_zero fun i hi => hf i hi γ hγ

theorem SlotOrder.mul {p : ℕ} {T : Finset (Fin p)} {N₁ N₂ : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set (ComplexSpace n)} (hV : IsOpen V) {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hfa : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V)) (hga : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V)
    (hf : SlotOrder T N₁ f w) (hg : SlotOrder T N₂ g w) :
    SlotOrder T (N₁ + N₂) (fun y => f y * g y) w := by
  intro γ hγ
  rw [teTaylor_mul hρ hV hfa hga hw γ]
  apply Finset.sum_eq_zero
  intro x hx
  have hxγ : x.1 + x.2 = γ := mem_teAntidiagonal.mp hx
  have hsplit : ∑ t ∈ T, γ t = ∑ t ∈ T, x.1 t + ∑ t ∈ T, x.2 t := by
    rw [← Finset.sum_add_distrib, ← hxγ]
    rfl
  by_cases h1 : ∑ t ∈ T, x.1 t < N₁
  · rw [hf x.1 h1, zero_mul]
  · have h2 : ∑ t ∈ T, x.2 t < N₂ := by omega
    rw [hg x.2 h2, mul_zero]

theorem slotOrder_prod {p : ℕ} {T : Finset (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set (ComplexSpace n)} (hV : IsOpen V) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin p → ℂ) × ComplexSpace n → ℂ} {N : ι → ℕ}
    (hfa : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) (hf : ∀ i ∈ s, SlotOrder T (N i) (f i) w) :
    SlotOrder T (∑ i ∈ s, N i) (fun y => ∏ i ∈ s, f i y) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using slotOrder_zero T (fun _ => (1 : ℂ)) w
  | insert a s ha ih =>
    have hs : AnalyticOnNhd ℂ (fun y => ∏ i ∈ s, f i y) (Metric.ball 0 ρ ×ˢ V) :=
      fun y hy => Finset.analyticAt_fun_prod _ fun i hi =>
        hfa i (Finset.mem_insert_of_mem hi) y hy
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y
      rw [Finset.prod_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact SlotOrder.mul hρ hV (hfa a (Finset.mem_insert_self a s)) hs hw
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfa i (Finset.mem_insert_of_mem hi))
        fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem SlotOrder.pow {p : ℕ} {T : Finset (Fin p)} {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set (ComplexSpace n)} (hV : IsOpen V) {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hfa : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V)) {w : ComplexSpace n} (hw : w ∈ V)
    (hf : SlotOrder T N f w) (j : ℕ) : SlotOrder T (j * N) (fun y => f y ^ j) w := by
  have h := slotOrder_prod hρ hV (Finset.range j) (f := fun _ => f) (N := fun _ => N)
    (fun _ _ => hfa) hw (fun _ _ => hf)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

/-! ### Flag evaluations: ordinary functions, sums, products, congruence, coefficients -/

private theorem teIter_zero {p : ℕ} (h : ComplexSpace n → ℂ) (L : ℕ)
    (x : (Fin p → ℂ) × ComplexSpace n) (hL : 0 < L) (v : Fin L → (Fin p → ℂ) × ComplexSpace n)
    (hv : (v ⟨0, hL⟩).2 = 0) :
    iteratedFDeriv ℂ L (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) x v = 0 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  set f : (Fin p → ℂ) × ComplexSpace n → ℂ := fun y => h y.2 with hf
  have hv0 : (v 0).2 = 0 := by simpa using hv
  have hinv : ∀ t : ℂ, iteratedFDeriv ℂ L' f (x + t • v 0) = iteratedFDeriv ℂ L' f x := by
    intro t
    have hcomp : (fun z => f (z + t • v 0)) = f := by
      funext z
      simp [hf, hv0]
    have hT := iteratedFDeriv_comp_add_right' (𝕜 := ℂ) L' (t • v 0) (f := f)
    rw [hcomp] at hT
    exact (congrFun hT x).symm
  have hfd : fderiv ℂ (iteratedFDeriv ℂ L' f) x (v 0) = 0 := by
    by_cases hd : DifferentiableAt ℂ (iteratedFDeriv ℂ L' f) x
    · have h1 : HasDerivAt (fun t : ℂ => x + t • v 0) (v 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (v 0)).const_add x
      have h2 : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ L' f (x + t • v 0))
          (fderiv ℂ (iteratedFDeriv ℂ L' f) x (v 0)) 0 := by
        exact HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hd.hasFDerivAt h1 (by simp)
      have hconst : (fun t : ℂ => iteratedFDeriv ℂ L' f (x + t • v 0)) =
          fun _ => iteratedFDeriv ℂ L' f x :=
        funext hinv
      rw [hconst] at h2
      exact h2.unique (hasDerivAt_const (0 : ℂ) _)
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  rw [iteratedFDeriv_succ_apply_left, hfd]
  rfl

private theorem teTaylor_ordinary_ne_zero {p : ℕ} (h : ComplexSpace n → ℂ) (z : ComplexSpace n)
    {β : Fin p → ℕ} (hβ : β ≠ 0) :
    smallTaylorCoeff (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) (0, z) β = 0 := by
  have hk : (multiIndexList β).length ≠ 0 := by
    obtain ⟨t, ht⟩ : ∃ t, β t ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hβ (funext hcon)
    have hmem : t ∈ multiIndexList β :=
      List.mem_flatMap.2 ⟨t, List.mem_finRange t, List.mem_replicate.2 ⟨ht, rfl⟩⟩
    exact (List.length_pos_of_mem hmem).ne'
  unfold smallTaylorCoeff
  rw [teIter_zero h (multiIndexList β).length (0, z) (Nat.pos_of_ne_zero hk) _ rfl, zero_div]

theorem teProductExponent_zero (P : FlagPresentation E) : P.productExponent 0 = 0 := by
  unfold FlagPresentation.productExponent
  simp [exponentOfCoordinates_zero]

/-- A function of the ordinary inputs evaluates to its germ at exponent zero. -/
theorem teEval_ordinary (P : FlagPresentation E) (h : ComplexSpace n → ℂ) :
    P.flagEvaluation (fun y => h y.2) = flagConstant m fun t => h (complexify t) := by
  classical
  have hzero : ∀ β : Fin P.count → ℕ, β ≠ 0 → P.smallCoeffGerm (fun y => h y.2) β = 0 := by
    intro β hβ
    unfold FlagPresentation.smallCoeffGerm
    have hfun : (fun t : Space n => smallTaylorCoeff
        (fun y : (Fin P.count → ℂ) × ComplexSpace n => h y.2) (0, complexify t) β) =
          fun _ => (0 : ℂ) := by
      funext t
      exact teTaylor_ordinary_ne_zero h _ hβ
    rw [hfun]
    exact teGerm_zero
  have hG : P.smallCoeffGerm (fun y => h y.2) 0 =
      ordinaryGermAt b (fun t => h (complexify t)) := by
    unfold FlagPresentation.smallCoeffGerm
    congr 1
    funext t
    exact teTaylor_order_zero _ _
  have hsum : ∀ ν : FlagExponent m,
      (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
          P.smallCoeffGerm (fun y => h y.2) β * ∏ t, P.factorGerm t ^ β t else 0) =
        if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0 := by
    intro ν
    rw [finsum_eq_single _ (0 : Fin P.count → ℕ)]
    · by_cases hν : ν = 0
      · subst hν
        simp [teProductExponent_zero, hG]
      · have hν' : (0 : FlagExponent m) ≠ ν := fun e => hν e.symm
        simp [teProductExponent_zero, hν, hν']
    · intro β hβ
      split_ifs <;> simp [hzero β hβ]
  have hfe : P.flagEvaluation (fun y => h y.2) = arrayOfCoeff (fun ν : FlagExponent m =>
      if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0) := by
    unfold FlagPresentation.flagEvaluation
    congr 1
    funext ν
    exact hsum ν
  have hsupp : PrefixLeftFinite (Function.support fun ν : FlagExponent m =>
      if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0) := by
    refine (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m))).mono ?_
    intro ν hν
    by_contra hne
    exact hν (if_neg fun e => hne (Set.mem_singleton_iff.mpr e))
  rw [hfe]
  unfold arrayOfCoeff flagConstant
  rw [dif_pos hsupp]
  apply CoefficientArray.ext
  funext ν
  simp [CoefficientArray.coeff_constantHom]

theorem teEval_const (P : FlagPresentation E) (c : ℂ) :
    P.flagEvaluation (fun _ => c) = flagConstant m fun _ => c :=
  teEval_ordinary P (fun _ => c)

theorem teEval_zero (P : FlagPresentation E) : P.flagEvaluation (fun _ => (0 : ℂ)) = 0 := by
  rw [teEval_const, teConst_zero]

theorem teEval_one (P : FlagPresentation E) : P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  rw [teEval_const, teConst_one]

theorem teEval_sum (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.flagEvaluation (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, P.flagEvaluation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using teEval_zero P
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hfun, P.flagEvaluation_add (hf a (Finset.mem_insert_self a s))
      (teSA_sum P s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem teEval_prod (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.flagEvaluation (fun y => ∏ i ∈ s, f i y) = ∏ i ∈ s, P.flagEvaluation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using teEval_one P
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y
      rw [Finset.prod_insert ha]
    rw [hfun, P.flagEvaluation_mul (hf a (Finset.mem_insert_self a s))
      (teSA_prod P s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.prod_insert ha]

theorem teEval_pow (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (j : ℕ) :
    P.flagEvaluation (fun y => f y ^ j) = P.flagEvaluation f ^ j := by
  have h := teEval_prod P (Finset.range j) (f := fun _ => f) (fun _ _ => hf)
  simpa [Finset.prod_const, Finset.card_range] using h

/-- The flag evaluation depends only on the function near the zero small arguments. -/
theorem teEval_congr (P : FlagPresentation E) {ρ : ℝ} {V : Set (ComplexSpace n)} (hρ : 0 < ρ)
    (hV : IsOpen V) (hb : complexify b ∈ V) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (h : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, f y = g y) :
    P.flagEvaluation f = P.flagEvaluation g := by
  have hU : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hgerm : ∀ β, P.smallCoeffGerm f β = P.smallCoeffGerm g β := by
    intro β
    unfold FlagPresentation.smallCoeffGerm
    apply teGerm_congr
    filter_upwards [teComplexify_eventually hV hb] with t ht
    have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈
        Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V := ⟨Metric.mem_ball_self hρ, ht⟩
    exact teTaylor_congr (Filter.eventually_of_mem (hU.mem_nhds hmem) h) β
  unfold FlagPresentation.flagEvaluation
  simp only [hgerm]

private theorem teProductExponent_mem_closure (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈
      AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  unfold FlagPresentation.productExponent
  have h : ∑ t, (β t : ℝ) • P.exponent t = ∑ t, β t • P.exponent t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
  rw [h, teExp_sum]
  refine AddSubmonoid.sum_mem _ fun t _ => ?_
  rw [teExp_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self t)) _

/-- At the last band a multi-index matches a prefix exactly when its product exponent is the
exponent of the prefix. -/
theorem teMatches_last_iff (P : FlagPresentation E) (α : Space m) (β : Fin P.count → ℕ) :
    P.Matches m le_rfl α β ↔ P.productExponent β = exponentOfCoordinates m α := by
  have hearly : ∀ t, P.Early m t := fun t => by
    unfold FlagPresentation.Early
    have hpos := P.exponent_positive t
    classical
    unfold flagFirstIndex
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exfalso
      have hv : P.exponent t = 0 := by
        funext i
        by_contra hne
        exact h ⟨i.val, i.isLt, hne⟩
      rw [hv, exponentOfCoordinates_zero] at hpos
      exact lt_irrefl _ hpos
  constructor
  · intro hβ
    unfold FlagPresentation.productExponent
    congr 1
    funext l
    have hl := hβ.2 l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa using hl
  · intro hβ
    refine ⟨fun t ht => absurd (hearly t) ht, fun l => ?_⟩
    have h := congrArg (exponentCoordinates m) hβ
    unfold FlagPresentation.productExponent at h
    rw [exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates] at h
    have hl := congrFun h l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl
    simpa using hl

theorem teFiber_finite (P : FlagPresentation E) (μ : FlagExponent m) :
    {β : Fin P.count → ℕ | P.productExponent β = μ}.Finite := by
  refine (P.matches_finite m le_rfl (exponentCoordinates m μ)).subset ?_
  intro β hβ
  rw [Set.mem_setOf_eq, teMatches_last_iff, exponentOfCoordinates_coordinates]
  exact hβ

private theorem teEval_plf (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    PrefixLeftFinite (Function.support fun ν : FlagExponent m =>
      ∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
        P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0) := by
  have hfin : PrefixLeftFinite (Set.range fun t => exponentOfCoordinates m (P.exponent t)) :=
    PrefixLeftFinite.of_finite (Set.finite_range _)
  have hpos : ∀ a ∈ Set.range (fun t => exponentOfCoordinates m (P.exponent t)), 0 < a := by
    rintro a ⟨t, rfl⟩
    exact P.exponent_positive t
  refine (hfin.addSubmonoid_closure hpos).mono ?_
  intro ν hν
  by_contra hnot
  apply hν
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  split_ifs with hβ
  · have hmem := teProductExponent_mem_closure P β
    rw [hβ] at hmem
    exact absurd hmem hnot
  · rfl

/-- The coefficient of a flag evaluation at an exponent, as a sum over its fibre. -/
theorem teEval_coeff (P : FlagPresentation E) (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (μ : FlagExponent m) :
    (P.flagEvaluation h).coeff μ = ∑ᶠ β : Fin P.count → ℕ,
      if P.productExponent β = μ then P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0 := by
  unfold FlagPresentation.flagEvaluation arrayOfCoeff
  rw [dif_pos (teEval_plf P h)]

/-- Two functions with the same Taylor germs on the fibre of an exponent have the same
coefficient there. -/
theorem teEval_coeff_congr (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {μ : FlagExponent m}
    (h : ∀ β, P.productExponent β = μ → P.smallCoeffGerm f β = P.smallCoeffGerm g β) :
    (P.flagEvaluation f).coeff μ = (P.flagEvaluation g).coeff μ := by
  rw [teEval_coeff, teEval_coeff]
  refine finsum_congr fun β => ?_
  split_ifs with hβ
  · rw [h β hβ]
  · rfl

/-- A function whose Taylor germs vanish on the fibre of an exponent has zero coefficient there. -/
theorem teEval_coeff_eq_zero (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {μ : FlagExponent m} (h : ∀ β, P.productExponent β = μ → P.smallCoeffGerm f β = 0) :
    (P.flagEvaluation f).coeff μ = 0 := by
  rw [teEval_coeff]
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  split_ifs with hβ
  · rw [h β hβ, zero_mul]
  · rfl

/-- A function of order at least `N` in the small arguments of `T` near the complexified base
point has zero coefficient at an exponent whose fibre has degree below `N` in `T`. -/
theorem teEval_coeff_eq_zero_of_slotOrder (P : FlagPresentation E) {T : Finset (Fin P.count)}
    {N : ℕ} {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} {μ : FlagExponent m}
    (hf : ∀ᶠ t in 𝓝 b, SlotOrder T N f (complexify t))
    (hμ : ∀ β, P.productExponent β = μ → ∑ t ∈ T, β t < N) :
    (P.flagEvaluation f).coeff μ = 0 := by
  apply teEval_coeff_eq_zero
  intro β hβ
  unfold FlagPresentation.smallCoeffGerm
  apply teGerm_eq_zero_of_eventually
  filter_upwards [hf] with t ht
  exact ht β (hμ β hβ)

end Hilbert16.AdditiveA
