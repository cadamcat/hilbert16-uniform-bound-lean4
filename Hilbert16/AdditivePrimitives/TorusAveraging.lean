import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Averaging over a diagonal circle action

A diagonal action of the circle with integer weights on `ℂ^m` multiplies the
`i`-th coordinate by `exp (2πi W_i θ)`. On an invariant open set, integrals of
an analytic function along the orbits against a continuous kernel are again
holomorphic, and their coordinate derivatives are integrals of the coordinate
derivatives against the kernel twisted by the corresponding character. At a
fixed point the jets of such an average are therefore the jets of the
integrand times a Fourier coefficient of the kernel.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Real

/-- The circle character of integer frequency `k`. -/
def circleChar (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (k : ℂ) * (θ : ℂ))

theorem circleChar_eq (k : ℤ) (θ : ℝ) :
    circleChar k θ = Complex.exp (((2 * π * k * θ : ℝ) : ℂ) * Complex.I) := by
  unfold circleChar; congr 1; push_cast; ring

@[simp] theorem norm_circleChar (k : ℤ) (θ : ℝ) : ‖circleChar k θ‖ = 1 := by
  rw [circleChar_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem circleChar_ne_zero (k : ℤ) (θ : ℝ) : circleChar k θ ≠ 0 := Complex.exp_ne_zero _

theorem circleChar_add (k : ℤ) (a b : ℝ) :
    circleChar k (a + b) = circleChar k a * circleChar k b := by
  unfold circleChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem circleChar_add_freq (k l : ℤ) (θ : ℝ) :
    circleChar (k + l) θ = circleChar k θ * circleChar l θ := by
  unfold circleChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem circleChar_zero_freq (θ : ℝ) : circleChar 0 θ = 1 := by
  simp [circleChar]

@[simp] theorem circleChar_zero (k : ℤ) : circleChar k 0 = 1 := by
  simp [circleChar]

@[simp] theorem circleChar_one (k : ℤ) : circleChar k 1 = 1 := by
  unfold circleChar
  have := Complex.exp_int_mul_two_pi_mul_I k
  rw [← this]; congr 1; push_cast; ring

theorem circleChar_neg_freq (k : ℤ) (θ : ℝ) : circleChar (-k) θ * circleChar k θ = 1 := by
  rw [← circleChar_add_freq]; simp

theorem continuous_circleChar (k : ℤ) : Continuous (circleChar k) := by
  unfold circleChar; fun_prop

theorem hasDerivAt_circleChar (k : ℤ) (θ : ℝ) :
    HasDerivAt (circleChar k) (2 * π * Complex.I * (k : ℂ) * circleChar k θ) θ := by
  unfold circleChar
  have h : HasDerivAt (fun t : ℝ => 2 * π * Complex.I * (k : ℂ) * (t : ℂ))
      (2 * π * Complex.I * (k : ℂ) * 1) θ :=
    ((hasDerivAt_id θ).ofReal_comp).const_mul _
  have h2 := h.cexp
  convert h2 using 1; ring

variable {m : ℕ}

/-- The diagonal circle action with integer weights. -/
def torusAct (W : Fin m → ℤ) (θ : ℝ) (x : ComplexSpace m) : ComplexSpace m :=
  fun i => circleChar (W i) θ * x i

/-- The same action as a continuous linear map. -/
def torusCLM (W : Fin m → ℤ) (θ : ℝ) : ComplexSpace m →L[ℂ] ComplexSpace m :=
  ContinuousLinearMap.pi fun i => circleChar (W i) θ • ContinuousLinearMap.proj i

@[simp] theorem torusCLM_apply (W : Fin m → ℤ) (θ : ℝ) (x : ComplexSpace m) :
    torusCLM W θ x = torusAct W θ x := by
  funext i; simp [torusCLM, torusAct]

theorem torusAct_add (W : Fin m → ℤ) (a b : ℝ) (x : ComplexSpace m) :
    torusAct W (a + b) x = torusAct W a (torusAct W b x) := by
  funext i; simp only [torusAct, circleChar_add]; ring

@[simp] theorem torusAct_zero (W : Fin m → ℤ) (x : ComplexSpace m) : torusAct W 0 x = x := by
  funext i; simp [torusAct]

@[simp] theorem torusAct_one (W : Fin m → ℤ) (x : ComplexSpace m) : torusAct W 1 x = x := by
  funext i; simp [torusAct]

theorem torusAct_add_one (W : Fin m → ℤ) (θ : ℝ) (x : ComplexSpace m) :
    torusAct W (θ + 1) x = torusAct W θ x := by
  rw [torusAct_add, torusAct_one]

theorem norm_torusAct_apply (W : Fin m → ℤ) (θ : ℝ) (x : ComplexSpace m) (i : Fin m) :
    ‖torusAct W θ x i‖ = ‖x i‖ := by
  simp [torusAct]

theorem norm_torusAct (W : Fin m → ℤ) (θ : ℝ) (x : ComplexSpace m) :
    ‖torusAct W θ x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (norm_torusAct_apply W θ x i).le.trans (norm_le_pi_norm x i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (norm_torusAct_apply W θ x i).symm.le.trans (norm_le_pi_norm _ i)

theorem norm_torusCLM_le (W : Fin m → ℤ) (θ : ℝ) : ‖torusCLM W θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [torusCLM_apply, norm_torusAct, one_mul]

theorem continuous_torusAct (W : Fin m → ℤ) :
    Continuous fun p : ℝ × ComplexSpace m => torusAct W p.1 p.2 := by
  refine continuous_pi fun i => ?_
  exact ((continuous_circleChar (W i)).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)

theorem continuous_torusCLM (W : Fin m → ℤ) : Continuous (torusCLM W) := by
  rw [continuous_clm_apply]
  intro y
  simp only [torusCLM_apply]
  exact (continuous_torusAct W).comp (continuous_id.prodMk continuous_const)

/-- A set preserved by the circle action. -/
def TorusInvariant (W : Fin m → ℤ) (U : Set (ComplexSpace m)) : Prop :=
  ∀ θ x, x ∈ U → torusAct W θ x ∈ U

theorem torusInvariant_ball (W : Fin m → ℤ) (r : ℝ) :
    TorusInvariant W (Metric.ball (0 : ComplexSpace m) r) := by
  intro θ x hx
  simpa [norm_torusAct] using hx

/-- An orbit average against a kernel. -/
def torusIntegral (W : Fin m → ℤ) (κ : ℝ → ℂ) (f : ComplexSpace m → ℂ)
    (x : ComplexSpace m) : ℂ :=
  ∫ θ in (0 : ℝ)..1, κ θ * f (torusAct W θ x)

/-- Coordinate derivative. -/
def coordDeriv (i : Fin m) (f : ComplexSpace m → ℂ) (x : ComplexSpace m) : ℂ :=
  fderiv ℂ f x (Pi.single i 1)

theorem complexProfileJet_cons (i : Fin m) (word : List (Fin m)) (f : ComplexSpace m → ℂ) :
    complexProfileJet (i :: word) f = coordDeriv i (complexProfileJet word f) := rfl

section Analytic

variable {U : Set (ComplexSpace m)}

theorem analyticOnNhd_coordDeriv {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (i : Fin m) : AnalyticOnNhd ℂ (coordDeriv i f) U := by
  intro x hx
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp (hf.fderiv x hx)

theorem analyticOnNhd_jet {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin m), AnalyticOnNhd ℂ (Elimination.complexProfileJet word f) U
  | [] => hf
  | i :: word => analyticOnNhd_coordDeriv (analyticOnNhd_jet hf word) i

/-- Jets are additive on analytic functions. -/
theorem complexProfileJet_add (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ word : List (Fin m), ∀ x ∈ U,
      Elimination.complexProfileJet word (f + g) x =
        Elimination.complexProfileJet word f x + Elimination.complexProfileJet word g x
  | [], _, _ => rfl
  | i :: word, x, hx => by
    rw [complexProfileJet_cons, complexProfileJet_cons, complexProfileJet_cons, coordDeriv,
      coordDeriv, coordDeriv]
    have heq : Elimination.complexProfileJet word (f + g) =ᶠ[𝓝 x]
        Elimination.complexProfileJet word f + Elimination.complexProfileJet word g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexProfileJet_add hU hf hg word y hy
    rw [heq.fderiv_eq, fderiv_add ((analyticOnNhd_jet hf word x hx).differentiableAt)
      ((analyticOnNhd_jet hg word x hx).differentiableAt)]
    rfl

/-- Jets commute with scalar multiplication. -/
theorem complexProfileJet_const_mul (hU : IsOpen U) {f : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (c : ℂ) :
    ∀ word : List (Fin m), ∀ x ∈ U,
      Elimination.complexProfileJet word (fun y => c * f y) x =
        c * Elimination.complexProfileJet word f x
  | [], _, _ => rfl
  | i :: word, x, hx => by
    rw [complexProfileJet_cons, complexProfileJet_cons, coordDeriv, coordDeriv]
    have heq : Elimination.complexProfileJet word (fun y => c * f y) =ᶠ[𝓝 x]
        fun y => c * Elimination.complexProfileJet word f y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexProfileJet_const_mul hU hf c word y hy
    rw [heq.fderiv_eq, fderiv_const_mul ((analyticOnNhd_jet hf word x hx).differentiableAt)]
    rfl

/-- Jets of functions that agree on an open set agree there. -/
theorem complexProfileJet_congr (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hfg : ∀ y ∈ U, f y = g y) :
    ∀ word : List (Fin m), ∀ x ∈ U,
      Elimination.complexProfileJet word f x = Elimination.complexProfileJet word g x
  | [], x, hx => hfg x hx
  | i :: word, x, hx => by
    rw [complexProfileJet_cons, complexProfileJet_cons, coordDeriv, coordDeriv]
    have heq : Elimination.complexProfileJet word f =ᶠ[𝓝 x]
        Elimination.complexProfileJet word g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexProfileJet_congr hU hfg word y hy
    rw [heq.fderiv_eq]

end Analytic

section Average

variable {U : Set (ComplexSpace m)} {W : Fin m → ℤ}

theorem continuousOn_orbit (hinv : TorusInvariant W U) {F : Type*} [TopologicalSpace F]
    {f : ComplexSpace m → F}
    (hf : ContinuousOn f U) {x : ComplexSpace m} (hx : x ∈ U) :
    Continuous fun θ : ℝ => f (torusAct W θ x) := by
  have hc : Continuous fun θ : ℝ => torusAct W θ x :=
    (continuous_torusAct W).comp (continuous_id.prodMk continuous_const)
  exact hf.comp_continuous hc fun θ => hinv θ x hx

theorem intervalIntegrable_orbit (hinv : TorusInvariant W U) {κ : ℝ → ℂ} (hκ : Continuous κ)
    {f : ComplexSpace m → ℂ} (hf : ContinuousOn f U) {x : ComplexSpace m} (hx : x ∈ U)
    (a b : ℝ) : IntervalIntegrable (fun θ => κ θ * f (torusAct W θ x)) volume a b :=
  (hκ.mul (continuousOn_orbit hinv hf hx)).intervalIntegrable a b

/-- Differentiation under the orbit average. -/
theorem hasFDerivAt_torusIntegral (hU : IsOpen U) (hinv : TorusInvariant W U)
    {κ : ℝ → ℂ} (hκ : Continuous κ) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x₀ : ComplexSpace m} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (torusIntegral W κ f)
      (∫ θ in (0 : ℝ)..1, κ θ • (fderiv ℂ f (torusAct W θ x₀)).comp (torusCLM W θ)) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcl : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  -- a uniform bound for the derivative on the compact orbit tube
  set T : Set (ComplexSpace m) :=
    (fun p : ℝ × ComplexSpace m => torusAct W p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ
      Metric.closedBall x₀ (ε / 2)) with hT
  have hTc : IsCompact T :=
    (isCompact_Icc.prod (isCompact_closedBall x₀ (ε / 2))).image (continuous_torusAct W)
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
    exact hinv θ y (hcl hy)
  have hfd : ContinuousOn (fderiv ℂ f) U := hf.fderiv.continuousOn
  obtain ⟨M, hM⟩ := (hTc.image_of_continuousOn (hfd.mono hTU)).isBounded.exists_norm_le
  obtain ⟨Kκ, hKκ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hκ.continuousOn
  have hFint : ∀ x ∈ U, IntervalIntegrable (fun θ => κ θ * f (torusAct W θ x)) volume 0 1 :=
    fun x hx => intervalIntegrable_orbit hinv hκ hf.continuousOn hx 0 1
  have hF'cont : Continuous fun θ : ℝ =>
      κ θ • (fderiv ℂ f (torusAct W θ x₀)).comp (torusCLM W θ) := by
    refine hκ.smul ?_
    have h1 : Continuous fun θ : ℝ => fderiv ℂ f (torusAct W θ x₀) :=
      continuousOn_orbit hinv hfd hx₀
    exact h1.clm_comp (continuous_torusCLM W)
  show HasFDerivAt (fun x => ∫ θ in (0 : ℝ)..1, κ θ * f (torusAct W θ x)) _ x₀
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x θ => κ θ * f (torusAct W θ x))
    (F' := fun x θ => κ θ • (fderiv ℂ f (torusAct W θ x)).comp (torusCLM W θ))
    (s := Metric.ball x₀ (ε / 2)) (bound := fun _ => Kκ * M)
    (Metric.ball_mem_nhds x₀ hε2) ?_ (hFint x₀ hx₀) ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    rw [uIoc_of_le zero_le_one]; exact (hFint x hx).1.aestronglyMeasurable
  · exact hF'cont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ hθ x hx => ?_
    have hθ' : θ ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hθ; exact ⟨hθ.1.le, hθ.2⟩
    have hxT : torusAct W θ x ∈ T :=
      ⟨(θ, x), ⟨hθ', Metric.ball_subset_closedBall hx⟩, rfl⟩
    have h1 : ‖fderiv ℂ f (torusAct W θ x)‖ ≤ M := hM _ ⟨_, hxT, rfl⟩
    have h2 : ‖κ θ‖ ≤ Kκ := hKκ θ hθ'
    calc ‖κ θ • (fderiv ℂ f (torusAct W θ x)).comp (torusCLM W θ)‖
        ≤ ‖κ θ‖ * (‖fderiv ℂ f (torusAct W θ x)‖ * ‖torusCLM W θ‖) := by
          rw [norm_smul]; gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Kκ * (M * 1) := by
          gcongr
          · exact (norm_nonneg _).trans h2
          · exact (norm_nonneg _).trans h1
          · exact norm_torusCLM_le W θ
      _ = Kκ * M := by ring
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun θ _ x hx => ?_
    have hxU : torusAct W θ x ∈ U := hinv θ x (hball (Metric.ball_subset_ball (by linarith) hx))
    have hfa : HasFDerivAt f (fderiv ℂ f (torusAct W θ x)) (torusCLM W θ x) := by
      rw [torusCLM_apply]; exact (hf _ hxU).differentiableAt.hasFDerivAt
    have hc := hfa.comp x (torusCLM W θ).hasFDerivAt
    have hc2 := hc.const_mul (κ θ)
    convert hc2 using 2
    simp [Function.comp_def]

/-- Coordinate derivatives of an orbit average. -/
theorem coordDeriv_torusIntegral (hU : IsOpen U) (hinv : TorusInvariant W U)
    {κ : ℝ → ℂ} (hκ : Continuous κ) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : ComplexSpace m} (hx : x ∈ U) (i : Fin m) :
    coordDeriv i (torusIntegral W κ f) x =
      torusIntegral W (fun θ => κ θ * circleChar (W i) θ) (coordDeriv i f) x := by
  rw [coordDeriv, (hasFDerivAt_torusIntegral hU hinv hκ hf hx).fderiv]
  have hF'cont : Continuous fun θ : ℝ =>
      κ θ • (fderiv ℂ f (torusAct W θ x)).comp (torusCLM W θ) := by
    refine hκ.smul ?_
    exact (continuousOn_orbit hinv hf.fderiv.continuousOn hx).clm_comp (continuous_torusCLM W)
  rw [ContinuousLinearMap.intervalIntegral_apply (hF'cont.intervalIntegrable 0 1)]
  unfold torusIntegral coordDeriv
  congr 1
  funext θ
  have hs : torusCLM W θ (Pi.single i 1) = circleChar (W i) θ • Pi.single i 1 := by
    rw [torusCLM_apply]
    funext j
    by_cases hij : j = i
    · subst hij; simp [torusAct]
    · simp [torusAct, Pi.single_apply, hij]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, hs, map_smul,
    smul_eq_mul]
  ring

theorem differentiableOn_torusIntegral (hU : IsOpen U) (hinv : TorusInvariant W U)
    {κ : ℝ → ℂ} (hκ : Continuous κ) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    DifferentiableOn ℂ (torusIntegral W κ f) U := fun x hx =>
  (hasFDerivAt_torusIntegral hU hinv hκ hf hx).differentiableAt.differentiableWithinAt

/-- The total frequency of a derivative word. -/
def wordFrequency (W : Fin m → ℤ) (word : List (Fin m)) : ℤ := (word.map W).sum

/-- Jets of an orbit average. -/
theorem complexProfileJet_torusIntegral (hU : IsOpen U) (hinv : TorusInvariant W U)
    {κ : ℝ → ℂ} (hκ : Continuous κ) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin m), ∀ x ∈ U,
      Elimination.complexProfileJet word (torusIntegral W κ f) x =
        torusIntegral W (fun θ => κ θ * circleChar (wordFrequency W word) θ)
          (Elimination.complexProfileJet word f) x
  | [], x, _ => by simp [wordFrequency, complexProfileJet]
  | i :: word, x, hx => by
    rw [complexProfileJet_cons, complexProfileJet_cons]
    have heq : Elimination.complexProfileJet word (torusIntegral W κ f) =ᶠ[𝓝 x]
        torusIntegral W (fun θ => κ θ * circleChar (wordFrequency W word) θ)
          (Elimination.complexProfileJet word f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexProfileJet_torusIntegral hU hinv hκ hf word y hy
    rw [coordDeriv, heq.fderiv_eq, ← coordDeriv,
      coordDeriv_torusIntegral (κ := fun θ => κ θ * circleChar (wordFrequency W word) θ) hU hinv
        (hκ.mul (continuous_circleChar _))
        (analyticOnNhd_jet hf word) hx i]
    unfold torusIntegral
    congr 1; funext θ
    simp only [wordFrequency, List.map_cons, List.sum_cons, circleChar_add_freq]
    ring

/-- Bound for an orbit average. -/
theorem norm_torusIntegral_le (hinv : TorusInvariant W U) {κ : ℝ → ℂ} {Kκ : ℝ}
    (hκ : ∀ θ ∈ Icc (0 : ℝ) 1, ‖κ θ‖ ≤ Kκ) {f : ComplexSpace m → ℂ} {M : ℝ}
    (hM : ∀ y ∈ U, ‖f y‖ ≤ M) {x : ComplexSpace m} (hx : x ∈ U) :
    ‖torusIntegral W κ f x‖ ≤ Kκ * M := by
  unfold torusIntegral
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Kκ * M) (f := fun θ => κ θ * f (torusAct W θ x)) ?_
  · simpa using h
  intro θ hθ
  rw [uIoc_of_le zero_le_one] at hθ
  rw [norm_mul]
  have hK0 : 0 ≤ Kκ := (norm_nonneg _).trans (hκ 0 ⟨le_rfl, zero_le_one⟩)
  exact mul_le_mul (hκ θ ⟨hθ.1.le, hθ.2⟩) (hM _ (hinv θ x hx)) (norm_nonneg _) hK0

end Average

section Euler

variable {U : Set (ComplexSpace m)} {W : Fin m → ℤ}

/-- The weighted Euler operator generating the action. -/
def torusEuler (W : Fin m → ℤ) (f : ComplexSpace m → ℂ) (x : ComplexSpace m) : ℂ :=
  ∑ i, (W i : ℂ) * x i * coordDeriv i f x

theorem fderiv_apply_eq_sum (f : ComplexSpace m → ℂ) (x v : ComplexSpace m) :
    fderiv ℂ f x v = ∑ i, v i * coordDeriv i f x := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : ComplexSpace m) = v i • Pi.single i 1 := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, map_smul, smul_eq_mul, coordDeriv]

/-- The derivative along an orbit is the Euler operator. -/
theorem hasDerivAt_orbit {f : ComplexSpace m → ℂ} {x : ComplexSpace m} {θ : ℝ}
    (hf : DifferentiableAt ℂ f (torusAct W θ x)) :
    HasDerivAt (fun t => f (torusAct W t x))
      (2 * π * Complex.I * torusEuler W f (torusAct W θ x)) θ := by
  have hγ : HasDerivAt (fun t => torusAct W t x)
      (fun i => 2 * π * Complex.I * (W i : ℂ) * circleChar (W i) θ * x i) θ := by
    rw [hasDerivAt_pi]
    intro i
    exact (hasDerivAt_circleChar (W i) θ).mul_const (x i)
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hγ
  refine h.congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars', fderiv_apply_eq_sum, torusEuler,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [torusAct]
  ring

theorem analyticOnNhd_torusEuler {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (torusEuler W f) U := by
  intro x hx
  unfold torusEuler
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((analyticAt_const.mul ((ContinuousLinearMap.proj i).analyticAt x)).mul
    (analyticOnNhd_coordDeriv hf i x hx))

/-- The Euler operator commutes with orbit averages. -/
theorem torusEuler_torusIntegral (hU : IsOpen U) (hinv : TorusInvariant W U)
    {κ : ℝ → ℂ} (hκ : Continuous κ) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : ComplexSpace m} (hx : x ∈ U) :
    torusEuler W (torusIntegral W κ f) x = torusIntegral W κ (torusEuler W f) x := by
  unfold torusEuler
  simp_rw [coordDeriv_torusIntegral hU hinv hκ hf hx]
  unfold torusIntegral
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)), IntervalIntegrable
      (fun θ => (W i : ℂ) * x i * (κ θ * circleChar (W i) θ * coordDeriv i f (torusAct W θ x)))
      volume 0 1 := by
    intro i _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.mul ((hκ.mul (continuous_circleChar _)).mul ?_)
    exact continuousOn_orbit hinv (analyticOnNhd_coordDeriv hf i).continuousOn hx
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finset_sum hint]
  congr 1; funext θ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [torusAct]
  ring

end Euler

section Kernels

variable {U : Set (ComplexSpace m)} {W : Fin m → ℤ}

/-- Projection kernel onto the frequency `n`. -/
def projKernel (n : ℤ) (θ : ℝ) : ℂ := circleChar (-n) θ

/-- Kernel inverting the Euler operator away from the frequency `n`, scaled by `D`. -/
def invKernel (D : ℕ) (n : ℤ) (θ : ℝ) : ℂ :=
  2 * π * Complex.I * (D : ℂ) * ((θ : ℂ) - 1 / 2) * circleChar (-n) θ

theorem continuous_projKernel (n : ℤ) : Continuous (projKernel n) := continuous_circleChar _

theorem continuous_invKernel (D : ℕ) (n : ℤ) : Continuous (invKernel D n) := by
  unfold invKernel
  exact ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).mul
    (continuous_circleChar _))

theorem norm_projKernel_le (n : ℤ) (θ : ℝ) : ‖projKernel n θ‖ ≤ 1 := by
  simp [projKernel]

theorem norm_invKernel_le (D : ℕ) (n : ℤ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖invKernel D n θ‖ ≤ π * D := by
  unfold invKernel
  rw [norm_mul, norm_circleChar, mul_one, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_natCast, Complex.norm_ofNat, mul_one]
  have h1 : ‖(θ : ℂ) - 1 / 2‖ ≤ 1 / 2 := by
    have : (θ : ℂ) - 1 / 2 = ((θ - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hθ.1, hθ.2]
  have hπ : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hπ]
  calc 2 * π * (D : ℝ) * ‖(θ : ℂ) - 1 / 2‖ ≤ 2 * π * D * (1 / 2) := by
        gcongr
    _ = π * D := by ring

theorem hasDerivAt_invKernel (D : ℕ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (invKernel D n)
      (2 * π * Complex.I * (D : ℂ) * projKernel n θ -
        2 * π * Complex.I * (n : ℂ) * invKernel D n θ) θ := by
  unfold invKernel projKernel
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * Complex.I * (D : ℂ) * ((t : ℂ) - 1 / 2))
      (2 * π * Complex.I * (D : ℂ) * 1) θ :=
    (((hasDerivAt_id θ).ofReal_comp).sub_const (1 / 2 : ℂ)).const_mul _
  have h2 := h1.mul (hasDerivAt_circleChar (-n) θ)
  convert h2 using 1
  push_cast; ring

/-- Integration by parts against the orbit derivative. -/
theorem integral_kernel_euler {κ κ' : ℝ → ℂ} (hκ : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt κ (κ' θ) θ)
    (hκ'c : Continuous κ') (hU : IsOpen U) (hinv : TorusInvariant W U)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) {x : ComplexSpace m} (hx : x ∈ U) :
    2 * π * Complex.I * torusIntegral W κ (torusEuler W f) x =
      (κ 1 - κ 0) * f x - torusIntegral W κ' f x := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => f (torusAct W t x))
      (2 * π * Complex.I * torusEuler W f (torusAct W θ x)) θ :=
    fun θ _ => hasDerivAt_orbit ((hf _ (hinv θ x hx)).differentiableAt)
  have hc : Continuous fun θ : ℝ => 2 * π * Complex.I * torusEuler W f (torusAct W θ x) :=
    continuous_const.mul (continuousOn_orbit hinv (analyticOnNhd_torusEuler hf).continuousOn hx)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hκ hd
    (hκ'c.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1)
  unfold torusIntegral
  simp only [torusAct_one, torusAct_zero] at h
  rw [← intervalIntegral.integral_const_mul]
  convert h using 1
  · congr 1; funext θ; ring
  · ring

/-- The Euler operator acts on the projection by its frequency. -/
theorem torusEuler_proj (hU : IsOpen U) (hinv : TorusInvariant W U) (n : ℤ)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) {x : ComplexSpace m} (hx : x ∈ U) :
    torusEuler W (torusIntegral W (projKernel n) f) x =
      (n : ℂ) * torusIntegral W (projKernel n) f x := by
  rw [torusEuler_torusIntegral hU hinv (continuous_projKernel n) hf hx]
  have h := integral_kernel_euler (κ := projKernel n)
    (κ' := fun θ => 2 * π * Complex.I * ((-n : ℤ) : ℂ) * projKernel n θ)
    (fun θ _ => hasDerivAt_circleChar (-n) θ)
    (continuous_const.mul (continuous_projKernel n)) hU hinv hf hx
  have hI : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsc : torusIntegral W (fun θ => 2 * π * Complex.I * ((-n : ℤ) : ℂ) * projKernel n θ) f x =
      2 * π * Complex.I * ((-n : ℤ) : ℂ) * torusIntegral W (projKernel n) f x := by
    unfold torusIntegral
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ; ring
  rw [hsc] at h
  simp only [projKernel, circleChar_one, circleChar_zero, sub_self, zero_mul, zero_sub] at h
  apply mul_left_cancel₀ hI
  rw [h]; push_cast; ring

/-- The Euler operator on the inverse kernel. -/
theorem torusEuler_inv (hU : IsOpen U) (hinv : TorusInvariant W U) (D : ℕ) (n : ℤ)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) {x : ComplexSpace m} (hx : x ∈ U) :
    torusEuler W (torusIntegral W (invKernel D n) f) x =
      (D : ℂ) * (f x - torusIntegral W (projKernel n) f x) +
        (n : ℂ) * torusIntegral W (invKernel D n) f x := by
  rw [torusEuler_torusIntegral hU hinv (continuous_invKernel D n) hf hx]
  have hc : Continuous fun θ => 2 * π * Complex.I * (D : ℂ) * projKernel n θ -
      2 * π * Complex.I * (n : ℂ) * invKernel D n θ :=
    (continuous_const.mul (continuous_projKernel n)).sub
      (continuous_const.mul (continuous_invKernel D n))
  have h := integral_kernel_euler (κ := invKernel D n)
    (fun θ _ => hasDerivAt_invKernel D n θ) hc hU hinv hf hx
  have hI : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsplit : torusIntegral W (fun θ => 2 * π * Complex.I * (D : ℂ) * projKernel n θ -
      2 * π * Complex.I * (n : ℂ) * invKernel D n θ) f x =
      2 * π * Complex.I * (D : ℂ) * torusIntegral W (projKernel n) f x -
        2 * π * Complex.I * (n : ℂ) * torusIntegral W (invKernel D n) f x := by
    unfold torusIntegral
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · congr 1; funext θ; ring
    · exact (continuous_const.mul ((continuous_projKernel n).mul
        (continuousOn_orbit hinv hf.continuousOn hx))).intervalIntegrable 0 1
    · exact (continuous_const.mul ((continuous_invKernel D n).mul
        (continuousOn_orbit hinv hf.continuousOn hx))).intervalIntegrable 0 1
  rw [hsplit] at h
  have h1 : invKernel D n 1 - invKernel D n 0 = 2 * π * Complex.I * (D : ℂ) := by
    simp only [invKernel, circleChar_one, circleChar_zero]; push_cast; ring
  rw [h1] at h
  apply mul_left_cancel₀ hI
  rw [h]; ring

/-- The projection is equivariant. -/
theorem torusIntegral_proj_act (hinv : TorusInvariant W U) (n : ℤ)
    {f : ComplexSpace m → ℂ} (hf : ContinuousOn f U) {x : ComplexSpace m} (hx : x ∈ U) (t : ℝ) :
    torusIntegral W (projKernel n) f (torusAct W t x) =
      circleChar n t * torusIntegral W (projKernel n) f x := by
  unfold torusIntegral projKernel
  have h1 : (∫ θ in (0 : ℝ)..1, circleChar (-n) θ * f (torusAct W θ (torusAct W t x))) =
      ∫ θ in (0 : ℝ)..1, circleChar n t *
        (circleChar (-n) (θ + t) * f (torusAct W (θ + t) x)) := by
    congr 1; funext θ
    rw [torusAct_add, circleChar_add]
    have := circleChar_neg_freq n t
    calc circleChar (-n) θ * f (torusAct W θ (torusAct W t x))
        = circleChar (-n) θ * (circleChar (-n) t * circleChar n t) *
            f (torusAct W θ (torusAct W t x)) := by rw [this, mul_one]
      _ = _ := by ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
    (fun u => circleChar (-n) u * f (torusAct W u x)), zero_add, add_comm 1 t]
  congr 1
  have hper : Function.Periodic (fun u => circleChar (-n) u * f (torusAct W u x)) 1 := by
    intro u
    simp only [circleChar_add, circleChar_one, mul_one, torusAct_add_one]
  have := hper.intervalIntegral_add_eq t 0
  rw [zero_add] at this
  exact this

theorem integral_sub_half : (∫ θ in (0 : ℝ)..1, ((θ : ℂ) - 1 / 2)) = 0 := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t : ℂ) * (t : ℂ) / 2 - (t : ℂ) / 2)
      ((θ : ℂ) - 1 / 2) θ := by
    intro θ _
    have h1 := (((hasDerivAt_id θ).ofReal_comp).mul ((hasDerivAt_id θ).ofReal_comp)).div_const
      (2 : ℂ)
    have h2 := ((hasDerivAt_id θ).ofReal_comp).div_const (2 : ℂ)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id, Complex.ofReal_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Complex.continuous_ofReal.sub continuous_const).intervalIntegrable 0 1)]
  norm_num

/-- The inverse kernel annihilates the projection. -/
theorem torusIntegral_inv_proj (hinv : TorusInvariant W U) (D : ℕ) (n : ℤ)
    {f : ComplexSpace m → ℂ} (hf : ContinuousOn f U) {x : ComplexSpace m} (hx : x ∈ U) :
    torusIntegral W (invKernel D n) (torusIntegral W (projKernel n) f) x = 0 := by
  unfold torusIntegral
  have h1 : (fun θ : ℝ => invKernel D n θ *
      (∫ s in (0 : ℝ)..1, projKernel n s * f (torusAct W s (torusAct W θ x)))) =
      fun θ : ℝ => (2 * π * Complex.I * (D : ℂ) * torusIntegral W (projKernel n) f x) *
        ((θ : ℂ) - 1 / 2) := by
    funext θ
    have := torusIntegral_proj_act hinv n hf hx θ
    unfold torusIntegral at this
    rw [this]
    unfold invKernel
    have h2 := circleChar_neg_freq n θ
    calc 2 * π * Complex.I * (D : ℂ) * ((θ : ℂ) - 1 / 2) * circleChar (-n) θ *
          (circleChar n θ * ∫ s in (0 : ℝ)..1, projKernel n s * f (torusAct W s x))
        = 2 * π * Complex.I * (D : ℂ) * ((θ : ℂ) - 1 / 2) *
            (circleChar (-n) θ * circleChar n θ) *
              ∫ s in (0 : ℝ)..1, projKernel n s * f (torusAct W s x) := by ring
      _ = _ := by rw [h2]; unfold torusIntegral; ring
  rw [h1, intervalIntegral.integral_const_mul, integral_sub_half, mul_zero]

end Kernels

section Fourier

theorem integral_circleChar {k : ℤ} (hk : k ≠ 0) : (∫ θ in (0 : ℝ)..1, circleChar k θ) = 0 := by
  have hI : (2 * π * Complex.I * (k : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => circleChar k t / (2 * π * Complex.I * k))
      (circleChar k θ) θ := by
    intro θ _
    have := (hasDerivAt_circleChar k θ).div_const (2 * π * Complex.I * k)
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_circleChar k).intervalIntegrable 0 1)]
  simp

/-- Fourier coefficient of the projection kernel. -/
theorem integral_projKernel_mul (n N : ℤ) :
    (∫ θ in (0 : ℝ)..1, projKernel n θ * circleChar N θ) = if N = n then 1 else 0 := by
  have h : ∀ θ, projKernel n θ * circleChar N θ = circleChar (N - n) θ := by
    intro θ; unfold projKernel; rw [← circleChar_add_freq]; congr 1; ring
  simp_rw [h]
  split_ifs with hN
  · subst hN; simp
  · exact integral_circleChar (sub_ne_zero.mpr hN)

/-- Fourier coefficient of the inverse kernel. -/
theorem integral_invKernel_mul (D : ℕ) (n N : ℤ) :
    (∫ θ in (0 : ℝ)..1, invKernel D n θ * circleChar N θ) =
      if N = n then 0 else (D : ℂ) / ((N - n : ℤ) : ℂ) := by
  have h : ∀ θ, invKernel D n θ * circleChar N θ =
      2 * π * Complex.I * (D : ℂ) * (((θ : ℂ) - 1 / 2) * circleChar (N - n) θ) := by
    intro θ; unfold invKernel
    rw [show N - n = -n + N by ring, circleChar_add_freq]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hN
  · subst hN; simp only [sub_self, circleChar_zero_freq, mul_one]
    rw [integral_sub_half, mul_zero]
  · set k := N - n with hkdef
    have hk : k ≠ 0 := sub_ne_zero.mpr hN
    have hI : (2 * π * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hu : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t : ℂ) - 1 / 2) 1 θ :=
      fun θ _ => ((hasDerivAt_id θ).ofReal_comp).sub_const _
    have hv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => circleChar k t / (2 * π * Complex.I * k))
        (circleChar k θ) θ := by
      intro θ _
      have := (hasDerivAt_circleChar k θ).div_const (2 * π * Complex.I * k)
      convert this using 1
      field_simp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      intervalIntegrable_const ((continuous_circleChar k).intervalIntegrable 0 1)
    rw [hibp]
    have h0 : (∫ θ in (0 : ℝ)..1, (1 : ℂ) * (circleChar k θ / (2 * π * Complex.I * k))) = 0 := by
      simp_rw [one_mul, div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, integral_circleChar hk, zero_mul]
    rw [h0]
    simp only [circleChar_one, circleChar_zero, Complex.ofReal_one, Complex.ofReal_zero]
    field_simp
    ring

end Fourier

end Hilbert16.AdditivePrimitives
