import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.ContinuousMap.Interval
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.Flows.AnalyticPathMap
/-!
# Volterra integration on continuous paths

The interval integral defines a bounded linear operator on continuous paths over a compact
interval. This operator is the integral part of the Picard equation.
-/

noncomputable section

open MeasureTheory
open ContinuousMap
open Filter
open scoped Topology
open scoped ContinuousMap

namespace Hilbert16.Flows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend a continuous path constantly outside its interval of definition. -/
private def intervalExtension (a b : ℝ) [Fact (a ≤ b)] :
    C(Set.Icc a b, E) →L[ℝ] C(ℝ, E) :=
  (projIccCM (α := ℝ) (a := a) (b := b)).compCLM ℝ E

omit [CompleteSpace E] in
@[simp]
private theorem intervalExtension_apply (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) (t : ℝ) :
    intervalExtension a b f t = f (Set.projIcc a b Fact.out t) := rfl

/-- The primitive of a continuous path, viewed again as a continuous path. -/
private def intervalPrimitive (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) : C(Set.Icc a b, E) :=
  ⟨fun t => ∫ s in a..t, intervalExtension a b f s,
    (intervalIntegral.continuous_primitive
      (fun x y => (intervalExtension a b f).continuous.intervalIntegrable x y) a).comp
        continuous_subtype_val⟩

omit [CompleteSpace E] in
private theorem intervalPrimitive_apply (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalPrimitive a b f t = ∫ s in a..t, intervalExtension a b f s := rfl

/-- The Volterra integral operator on continuous paths over a compact real interval. -/
def intervalIntegralOperator (a b : ℝ) (hab : a ≤ b) :
    C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  let L : C(Set.Icc a b, E) →ₗ[ℝ] C(Set.Icc a b, E) :=
    { toFun := intervalPrimitive a b
      map_add' := fun f g => by
        ext t
        rw [intervalPrimitive_apply, ContinuousMap.add_apply, intervalPrimitive_apply,
          intervalPrimitive_apply]
        rw [map_add]
        exact intervalIntegral.integral_add
          ((intervalExtension a b f).continuous.intervalIntegrable _ _)
          ((intervalExtension a b g).continuous.intervalIntegrable _ _)
      map_smul' := fun c f => by
        ext t
        rw [intervalPrimitive_apply, ContinuousMap.smul_apply, intervalPrimitive_apply]
        rw [map_smul]
        simpa only [ContinuousMap.smul_apply, RingHom.id_apply] using
          intervalIntegral.integral_smul c (intervalExtension a b f) }
  have L_apply (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
      L f t = intervalPrimitive a b f t := rfl
  exact LinearMap.mkContinuous L (b - a) fun f => by
    apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg f))).2
    intro t
    rw [L_apply, intervalPrimitive_apply]
    calc
      ‖∫ s in a..(t : ℝ), intervalExtension a b f s‖ ≤ ‖f‖ * |(t : ℝ) - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
          ContinuousMap.norm_coe_le_norm f (projIccCM s)
      _ ≤ (b - a) * ‖f‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.2.1), mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) (norm_nonneg f)

omit [CompleteSpace E] in
@[simp]
theorem intervalIntegralOperator_apply (a b : ℝ) (hab : a ≤ b)
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalIntegralOperator a b hab f t =
      ∫ s in a..t, f (Set.projIcc a b hab s) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  rw [intervalIntegralOperator]
  rfl

/-- Volterra integration on the unit interval. -/
def unitIntervalIntegral :
    C(Set.Icc (0 : ℝ) 1, E) →L[ℝ] C(Set.Icc (0 : ℝ) 1, E) :=
  intervalIntegralOperator 0 1 zero_le_one

omit [CompleteSpace E] in
@[simp]
theorem unitIntervalIntegral_apply (f : C(Set.Icc (0 : ℝ) 1, E))
    (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalIntegral f t =
      ∫ s in (0 : ℝ)..t, f (Set.projIcc 0 1 zero_le_one s) := by
  simpa only [unitIntervalIntegral] using
    intervalIntegralOperator_apply (E := E) 0 1 zero_le_one f t

universe u v w

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- An analytic equation with an invertible derivative in the unknown variable has an analytic
local solution. -/
theorem exists_analytic_implicit_section
    {f : A × F → G} {u : A × F}
    (hf : AnalyticAt ℝ f u)
    (hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ A F).IsInvertible)
    (hzero : f u = 0) :
    ∃ g : A → F, AnalyticAt ℝ g u.1 ∧ g u.1 = u.2 ∧
      ∀ᶠ a in 𝓝 u.1, f (a, g a) = 0 := by
  let df := hf.hasStrictFDerivAt
  let φ := df.implicitFunctionDataOfProdDomain hinv
  let g : A → F := fun a => (φ.implicitFunction (0 : G) a).2
  have hprod : AnalyticAt ℝ φ.prodFun φ.pt := by
    change AnalyticAt ℝ (fun z : A × F => (f z, z.1)) u
    exact hf.prod analyticAt_fst
  have huncurry :=
    Hilbert16.Flows.ImplicitFunctionData.analyticAt_implicitFunction_uncurry φ hprod
  have hproject : AnalyticAt ℝ
      (fun z : G × A => (φ.implicitFunction.uncurry z).2) (f u, u.1) := by
    exact AnalyticAt.comp (g := fun z : A × F => z.2)
      (f := φ.implicitFunction.uncurry) (x := (f u, u.1))
      (analyticAt_snd (𝕜 := ℝ)
        (p := φ.implicitFunction.uncurry (f u, u.1))) huncurry
  have hprojectZero : AnalyticAt ℝ
      (fun z : G × A => (φ.implicitFunction.uncurry z).2) (0, u.1) := by
    rw [← hzero]
    exact hproject
  have hparameter : AnalyticAt ℝ (fun a : A => ((0 : G), a)) u.1 :=
    (analyticAt_const (v := (0 : G)) (x := u.1)).prod analyticAt_id
  have hg : AnalyticAt ℝ g u.1 := by
    change AnalyticAt ℝ
      ((fun z : G × A => (φ.implicitFunction.uncurry z).2) ∘ fun a : A => (0, a)) u.1
    exact AnalyticAt.comp (g := fun z : G × A => (φ.implicitFunction.uncurry z).2)
      (f := fun a : A => (0, a)) (x := u.1) hprojectZero hparameter
  have hφbase : φ.implicitFunction (f u) u.1 = u := by
    simpa [φ, df] using φ.implicitFunction_apply_image.self_of_nhds
  have hgbase : g u.1 = u.2 := by
    change (φ.implicitFunction (0 : G) u.1).2 = u.2
    rw [← hzero]
    exact congrArg Prod.snd hφbase
  have hroot : ∀ᶠ a in 𝓝 u.1, f (a, g a) = 0 := by
    simpa [g, hzero, HasStrictFDerivAt.implicitFunctionOfProdDomain] using
      df.eventually_apply_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, hgbase, ?_⟩
  filter_upwards [hroot] with a ha
  exact ha

universe uP uX

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

abbrev UnitIntervalPath (E : Type*) [TopologicalSpace E] := C(Set.Icc (0 : ℝ) 1, E)

/-- On the interior of the unit interval, the constant extension of a Volterra integral has the
integrand as its derivative. -/
theorem hasDerivAt_unitIntervalIntegral_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f u : UnitIntervalPath E) (h : ℝ)
    (hu : u = h • unitIntervalIntegral f) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => u (Set.projIcc 0 1 zero_le_one t))
      (h • f ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩⟩) s := by
  haveI : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  let F := intervalExtension 0 1 f
  have hprimitive : HasDerivAt
      (fun t => ∫ r in (0 : ℝ)..t, F r) (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (F.continuous.intervalIntegrable _ _)
      F.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter F.continuous.continuousAt
  have hval : F s = f ⟨s, hsIcc⟩ := by
    change intervalExtension 0 1 f s = f ⟨s, hsIcc⟩
    rw [intervalExtension_apply]
    rw [Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one) hsIcc]
  have hevent : (fun t => u (Set.projIcc 0 1 zero_le_one t)) =ᶠ[𝓝 s]
      (fun t => h • ∫ r in (0 : ℝ)..t, F r) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htproj : Set.projIcc 0 1 zero_le_one t = ⟨t, htIcc⟩ :=
      Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one) htIcc
    rw [hu, htproj, ContinuousMap.smul_apply, unitIntervalIntegral_apply]
    congr 1
  exact (hprimitive.congr_deriv hval).const_smul h |>.congr_of_eventuallyEq hevent

/-- The Volterra integral extension has the expected right derivative at the initial endpoint. -/
theorem hasDerivWithinAt_unitIntervalIntegral_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f u : UnitIntervalPath E) (h : ℝ)
    (hu : u = h • unitIntervalIntegral f) {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    HasDerivWithinAt (fun t => u (Set.projIcc 0 1 zero_le_one t))
      (h • f ⟨s, ⟨hs.1, le_of_lt hs.2⟩⟩) (Set.Ici s) s := by
  haveI : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_of_lt hs.2⟩
  let F := intervalExtension 0 1 f
  let I : ℝ → E := fun t => ∫ r in (0 : ℝ)..t, F r
  have hprimitive : HasDerivAt I (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (F.continuous.intervalIntegrable _ _)
      F.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter F.continuous.continuousAt
  have hval : F s = f ⟨s, hsIcc⟩ := by
    change intervalExtension 0 1 f s = f ⟨s, hsIcc⟩
    rw [intervalExtension_apply]
    rw [Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one) hsIcc]
  have hsIio : s ∈ Set.Iio (1 : ℝ) := hs.2
  have hIio : ∀ᶠ t in 𝓝 s, t ∈ Set.Iio (1 : ℝ) :=
    (show IsOpen (Set.Iio (1 : ℝ)) from isOpen_Iio).mem_nhds hsIio
  have hright : ∀ᶠ t in 𝓝[Set.Ici s] s, t ∈ Set.Iio 1 :=
    hIio.filter_mono nhdsWithin_le_nhds
  have hevent : (fun t => u (Set.projIcc 0 1 zero_le_one t)) =ᶠ[𝓝[Set.Ici s] s]
      (fun t => h • I t) := by
    filter_upwards [hright, self_mem_nhdsWithin] with t ht1 ht2
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs.1 ht2, le_of_lt ht1⟩
    have htproj : Set.projIcc 0 1 zero_le_one t = ⟨t, htIcc⟩ :=
      Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one) htIcc
    rw [hu, htproj, ContinuousMap.smul_apply, unitIntervalIntegral_apply]
    congr 1
  exact ((hprimitive.congr_deriv hval).const_smul h).hasDerivWithinAt
    |>.congr_of_eventuallyEq hevent (hevent.eq_of_nhdsWithin (show s ∈ Set.Ici s by simp))

/-- The linear path of parameter, time, and state perturbations for a scaled ODE segment. -/
def scaledPicardInputLinearMap :
    (((P × X) × ℝ) × UnitIntervalPath X) →ₗ[ℝ] UnitIntervalPath (P × ℝ × X) where
  toFun z := ⟨fun s => (z.1.1.1, (z.1.2 * (s : ℝ), z.1.1.2 + z.2 s)), by fun_prop⟩
  map_add' z w := by
    ext s
    · rfl
    · change (z.1.2 + w.1.2) * (s : ℝ) = z.1.2 * (s : ℝ) + w.1.2 * (s : ℝ)
      ring
    · change z.1.1.2 + w.1.1.2 + (z.2 s + w.2 s) =
        (z.1.1.2 + z.2 s) + (w.1.1.2 + w.2 s)
      abel
  map_smul' c z := by
    ext s
    · rfl
    · change (c * z.1.2) * (s : ℝ) = c * (z.1.2 * (s : ℝ))
      ring
    · change c • z.1.1.2 + c • z.2 s = c • (z.1.1.2 + z.2 s)
      rw [smul_add]

/-- The bounded path map assembling parameter, rescaled time, and state variation. -/
def scaledPicardInput :
    (((P × X) × ℝ) × UnitIntervalPath X) →L[ℝ] UnitIntervalPath (P × ℝ × X) := by
  let L := scaledPicardInputLinearMap (P := P) (X := X)
  have hbound (z : ((P × X) × ℝ) × UnitIntervalPath X) : ‖L z‖ ≤ 2 * ‖z‖ := by
    have hp : ‖z.1.1.1‖ ≤ ‖z‖ := by
      calc
        ‖z.1.1.1‖ ≤ ‖z.1.1‖ := by
          simp only [Prod.norm_def]
          exact le_max_left _ _
        _ ≤ ‖z.1‖ := by
          simp only [Prod.norm_def]
          exact le_max_left _ _
        _ ≤ ‖z‖ := by
          simp only [Prod.norm_def]
          exact le_max_left _ _
    have hx : ‖z.1.1.2‖ ≤ ‖z‖ := by
      calc
        ‖z.1.1.2‖ ≤ ‖z.1.1‖ := by
          simp only [Prod.norm_def]
          exact le_max_right _ _
        _ ≤ ‖z.1‖ := by
          simp only [Prod.norm_def]
          exact le_max_left _ _
        _ ≤ ‖z‖ := by
          simp only [Prod.norm_def]
          exact le_max_left _ _
    have ht : ‖z.1.2‖ ≤ ‖z‖ := by
      calc
        ‖z.1.2‖ ≤ ‖z.1‖ := by
          simp only [Prod.norm_def]
          exact le_max_right _ _
        _ ≤ ‖z‖ := by
          simp only [Prod.norm_def]
          exact le_max_left _ _
    have hu : ‖z.2‖ ≤ ‖z‖ := by
      simp only [Prod.norm_def]
      exact le_max_right _ _
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    have hs : ‖(s : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]
      exact s.2.2
    have htime : ‖z.1.2 * (s : ℝ)‖ ≤ ‖z‖ := by
      calc
        ‖z.1.2 * (s : ℝ)‖ = ‖z.1.2‖ * ‖(s : ℝ)‖ := norm_mul _ _
        _ ≤ ‖z‖ * 1 := mul_le_mul ht hs (norm_nonneg _) (by positivity)
        _ = ‖z‖ := mul_one _
    have hstate : ‖z.1.1.2 + z.2 s‖ ≤ ‖z‖ + ‖z‖ := by
      calc
        ‖z.1.1.2 + z.2 s‖ ≤ ‖z.1.1.2‖ + ‖z.2 s‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ‖z‖ := add_le_add hx (by
          exact (ContinuousMap.norm_coe_le_norm z.2 s).trans hu)
    have hstate' : ‖z.1.1.2 + z.2 s‖ ≤ 2 * ‖z‖ := by
      nlinarith [hstate]
    change ‖(z.1.1.1, (z.1.2 * (s : ℝ), z.1.1.2 + z.2 s))‖ ≤ 2 * ‖z‖
    calc
      ‖(z.1.1.1, (z.1.2 * (s : ℝ), z.1.1.2 + z.2 s))‖ =
          max ‖z.1.1.1‖ (max ‖z.1.2 * (s : ℝ)‖ ‖z.1.1.2 + z.2 s‖) := by
            simp only [Prod.norm_def]
      _ ≤ max ‖z‖ (max ‖z‖ (2 * ‖z‖)) := by
          apply max_le
          · exact hp.trans (le_max_left _ _)
          · apply max_le
            · exact htime.trans (le_max_left _ _)
            · exact hstate'.trans ((le_max_right _ _).trans (le_max_right _ _))
      _ ≤ 2 * ‖z‖ := by
          apply max_le
          · nlinarith [norm_nonneg z]
          · apply max_le
            · nlinarith [norm_nonneg z]
            · exact le_rfl
  exact LinearMap.mkContinuous L 2 hbound

@[simp]
theorem scaledPicardInput_apply (a : (P × X) × ℝ) (u : UnitIntervalPath X)
    (s : Set.Icc (0 : ℝ) 1) :
    scaledPicardInput (a, u) s = (a.1.1, a.2 * (s : ℝ), a.1.2 + u s) := rfl

/-- The residual equation for a Picard path over a rescaled unit interval. -/
def scaledPicardResidual (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X) :
    (((P × X) × ℝ) × UnitIntervalPath X) → UnitIntervalPath X := fun z =>
  z.2 - z.1.2 • unitIntervalIntegral (N (scaledPicardInput z))

/-- The scaled Picard residual is analytic at zero whenever its vector-field path map is. -/
theorem analyticAt_scaledPicardResidual
    {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    (hN : AnalyticAt ℝ N 0) :
    AnalyticAt ℝ (scaledPicardResidual N) 0 := by
  have hinput : AnalyticAt ℝ (scaledPicardInput (P := P) (X := X))
      (0 : ((P × X) × ℝ) × UnitIntervalPath X) :=
    (scaledPicardInput (P := P) (X := X)).analyticAt _
  have hinputZero : scaledPicardInput (P := P) (X := X)
      (0 : ((P × X) × ℝ) × UnitIntervalPath X) = 0 := map_zero _
  have hNinput : AnalyticAt ℝ (N ∘ scaledPicardInput) 0 :=
    hN.comp_of_eq hinput hinputZero
  have hintegral : AnalyticAt ℝ
      (fun z => unitIntervalIntegral (N (scaledPicardInput z))) 0 := by
    exact (unitIntervalIntegral (E := X)).analyticAt (N 0) |>.comp_of_eq hNinput (by simp)
  have htimeParam : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.2) 0 := analyticAt_snd
  have htime : AnalyticAt ℝ (fun z : ((P × X) × ℝ) × UnitIntervalPath X => z.1.2) 0 := by
    exact htimeParam.comp_of_eq analyticAt_fst (by simp)
  change AnalyticAt ℝ
    (fun z => z.2 - z.1.2 • unitIntervalIntegral (N (scaledPicardInput z))) 0
  exact analyticAt_snd.sub (htime.smul hintegral)

/-- The derivative of the residual in its unknown path variable is the identity at zero. -/
theorem scaledPicardResidual_partialDerivative_isInvertible
    {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    (hN : AnalyticAt ℝ N 0) :
    ((fderiv ℝ (scaledPicardResidual N) 0) ∘L
      ContinuousLinearMap.inr ℝ ((P × X) × ℝ) (UnitIntervalPath X)).IsInvertible := by
  have hslice : (fun u : UnitIntervalPath X => scaledPicardResidual N (0, u)) = id := by
    funext u
    simp [scaledPicardResidual]
  have hR : AnalyticAt ℝ (scaledPicardResidual N) 0 :=
    analyticAt_scaledPicardResidual (N := N) hN
  have hRderiv : HasFDerivAt (scaledPicardResidual N)
      (fderiv ℝ (scaledPicardResidual N) 0) 0 := hR.hasStrictFDerivAt.hasFDerivAt
  have hcomp := hRderiv.comp 0
    (ContinuousLinearMap.inr ℝ ((P × X) × ℝ) (UnitIntervalPath X)).hasFDerivAt
  have hcompId : HasFDerivAt id
      ((fderiv ℝ (scaledPicardResidual N) 0).comp
        (ContinuousLinearMap.inr ℝ ((P × X) × ℝ) (UnitIntervalPath X))) 0 := by
    simpa [Function.comp_def, hslice] using hcomp
  have hderiv : (fderiv ℝ (scaledPicardResidual N) 0).comp
      (ContinuousLinearMap.inr ℝ ((P × X) × ℝ) (UnitIntervalPath X)) =
        ContinuousLinearMap.id ℝ (UnitIntervalPath X) :=
    hcompId.unique (hasFDerivAt_id 0)
  rw [hderiv]
  exact ⟨ContinuousLinearEquiv.refl ℝ (UnitIntervalPath X), by ext u; rfl⟩

/-- An analytic vector field has an analytic local Picard path family at zero duration. -/
theorem exists_analytic_picard_path
    {f : P × ℝ × X → X} {q₀ : P × ℝ × X} (hf : AnalyticAt ℝ f q₀) :
    ∃ (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X)
      (g : ((P × X) × ℝ) → UnitIntervalPath X),
      AnalyticAt ℝ N 0 ∧
      (∀ᶠ v in 𝓝 (0 : UnitIntervalPath (P × ℝ × X)), ∀ s,
        N v s = f (q₀ + v s)) ∧
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), scaledPicardResidual N (a, g a) = 0 := by
  obtain ⟨N, hN, hNmap⟩ :=
    AnalyticPathMap.exists_analytic_path_map (K := Set.Icc (0 : ℝ) 1) hf
  have hres : AnalyticAt ℝ (scaledPicardResidual N) 0 := analyticAt_scaledPicardResidual hN
  have hinv := scaledPicardResidual_partialDerivative_isInvertible hN
  have hzero : scaledPicardResidual N 0 = 0 := by
    simp [scaledPicardResidual]
  obtain ⟨g, hg, hgzero, hroot⟩ :=
    exists_analytic_implicit_section hres hinv hzero
  exact ⟨N, g, hN, hNmap, hg, hgzero, hroot⟩

/-- The implicit correction paths stay in the neighborhood where the path map agrees with the
original vector field. -/
theorem eventually_scaledPicard_path_map_eq
    {f : P × ℝ × X → X} {q₀ : P × ℝ × X}
    {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X}
    (hNmap : ∀ᶠ v in 𝓝 (0 : UnitIntervalPath (P × ℝ × X)), ∀ s,
      N v s = f (q₀ + v s))
    (hg : AnalyticAt ℝ g 0) (hgzero : g 0 = 0) :
    ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), ∀ s,
      N (scaledPicardInput (a, g a)) s =
        f (q₀ + scaledPicardInput (a, g a) s) := by
  let κ : ((P × X) × ℝ) → UnitIntervalPath (P × ℝ × X) :=
    fun a => scaledPicardInput (a, g a)
  have hpair : ContinuousAt (fun a : (P × X) × ℝ => (a, g a)) 0 :=
    continuousAt_id.prodMk hg.continuousAt
  let z₀ : (((P × X) × ℝ) × UnitIntervalPath X) :=
    Prod.mk (0 : (P × X) × ℝ) (g 0)
  have houter : ContinuousAt scaledPicardInput z₀ :=
    scaledPicardInput.continuous.continuousAt
  have hκc : ContinuousAt κ 0 := by
    change ContinuousAt (fun a => scaledPicardInput (a, g a)) 0
    exact ContinuousAt.comp_of_eq houter hpair (by simp [z₀, hgzero])
  have hκ : Tendsto κ (𝓝 0) (𝓝 0) := by
    have hκ0 : κ 0 = 0 := by
      change scaledPicardInput (0, g 0) = 0
      rw [hgzero]
      exact map_zero _
    have ht : Tendsto κ (𝓝 0) (𝓝 (κ 0)) := by
      simpa only [κ] using hκc.tendsto
    rw [hκ0] at ht
    exact ht
  exact hκ.eventually hNmap

/-- Near zero parameters, every point of the scaled Picard input path stays in any prescribed
neighborhood of its base point. -/
theorem eventually_scaledPicardInput_path_mem
    {q₀ : P × ℝ × X} {g : ((P × X) × ℝ) → UnitIntervalPath X}
    (hg : AnalyticAt ℝ g 0) (hgzero : g 0 = 0)
    {S : Set (P × ℝ × X)} (hS : IsOpen S) (hq₀ : q₀ ∈ S) :
    ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ),
      ∀ s : Set.Icc (0 : ℝ) 1, q₀ + scaledPicardInput (a, g a) s ∈ S := by
  let κ : ((P × X) × ℝ) → UnitIntervalPath (P × ℝ × X) :=
    fun a => scaledPicardInput (a, g a)
  have hpair : ContinuousAt (fun a : (P × X) × ℝ => (a, g a)) 0 :=
    continuousAt_id.prodMk hg.continuousAt
  let z₀ : (((P × X) × ℝ) × UnitIntervalPath X) := (0, g 0)
  have houter : ContinuousAt scaledPicardInput z₀ :=
    scaledPicardInput.continuous.continuousAt
  have hκc : ContinuousAt κ 0 := by
    change ContinuousAt (fun a => scaledPicardInput (a, g a)) 0
    exact ContinuousAt.comp_of_eq houter hpair (by simp [z₀])
  have hκ0 : κ 0 = 0 := by
    change scaledPicardInput (0, g 0) = 0
    rw [hgzero]
    exact map_zero _
  have hκ : Tendsto κ (𝓝 0) (𝓝 0) := by
    have h := hκc.tendsto
    change Tendsto κ (𝓝 0) (𝓝 (κ 0)) at h
    rw [hκ0] at h
    exact h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hq₀)
  have hnorm : ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), ‖κ a‖ < r :=
    hκ.eventually (Metric.ball_mem_nhds 0 hr)
  filter_upwards [hnorm] with a ha s
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖q₀ + κ a s - q₀‖ = ‖κ a s‖ := by simp
    _ ≤ ‖κ a‖ := ContinuousMap.norm_coe_le_norm (κ a) s
    _ < r := ha

/-- The normalized Picard trajectory has the right derivative from the initial endpoint. -/
theorem hasDerivWithinAt_scaledPicardSegment_start
    {f : P × ℝ × X → X} {q₀ : P × ℝ × X}
    (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X)
    (g : ((P × X) × ℝ) → UnitIntervalPath X) (a : (P × X) × ℝ)
    (hroot : scaledPicardResidual N (a, g a) = 0)
    (hactual : ∀ s, N (scaledPicardInput (a, g a)) s =
      f (q₀ + scaledPicardInput (a, g a) s)) :
    HasDerivWithinAt
      (fun t => (q₀.2.2 + a.1.2) + g a (Set.projIcc 0 1 zero_le_one t))
      (a.2 • f (q₀ + scaledPicardInput (a, g a)
        ⟨0, ⟨le_rfl, by norm_num⟩⟩)) (Set.Ici 0) 0 := by
  have hpath : g a = a.2 • unitIntervalIntegral (N (scaledPicardInput (a, g a))) :=
    sub_eq_zero.mp (by simpa [scaledPicardResidual] using hroot)
  have hs : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, by norm_num⟩
  have hderiv := hasDerivWithinAt_unitIntervalIntegral_extension
    (N (scaledPicardInput (a, g a))) (g a) a.2 hpath hs
  have hstate := hderiv.const_add (q₀.2.2 + a.1.2)
  exact hstate.congr_deriv (congrArg (fun x => a.2 • x)
    (hactual ⟨0, ⟨le_rfl, by norm_num⟩⟩))

/-- Reparameterizing a normalized Picard segment by a positive duration gives an ODE solution in
actual time, including its initial right derivative. -/
theorem hasDerivWithinAt_reparameterize_scaledPicardSegment
    {V : ℝ → X → X} {y : ℝ → X} {h : ℝ} (hh : 0 < h)
    (hstart : HasDerivWithinAt y (h • V 0 (y 0)) (Set.Ici 0) 0)
    (hinterior : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt y (h • V (h * s) (y s)) s) :
    ∀ t ∈ Set.Ico (0 : ℝ) h,
      HasDerivWithinAt (fun u => y (u / h)) (V t (y (t / h))) (Set.Ici t) t := by
  intro t ht
  by_cases hzero : t = 0
  · subst t
    have hinner : HasDerivAt (fun u : ℝ => u / h) h⁻¹ 0 := by
      simpa [one_div] using (hasDerivAt_id (0 : ℝ)).div_const h
    have hmap : Set.MapsTo (fun u : ℝ => u / h) (Set.Ici 0) (Set.Ici 0) := by
      intro u hu
      exact Set.mem_Ici.mpr (div_nonneg hu (le_of_lt hh))
    have hcompF : HasFDerivWithinAt (fun u : ℝ => y (u / h)) _ (Set.Ici 0) 0 :=
      hstart.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
        hinner.hasDerivWithinAt hmap (by simp)
    have hcomp' : HasDerivWithinAt (fun u : ℝ => y (u / h))
        (h⁻¹ • (h • V 0 (y 0))) (Set.Ici 0) 0 := by
      simpa [Function.comp_def] using hcompF.hasDerivWithinAt
    have hderiv : h⁻¹ • (h • V 0 (y 0)) = V 0 (y 0) := by
      rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    simpa [hderiv] using hcomp'
  · have hnot : (0 : ℝ) ≠ t := fun heq => hzero heq.symm
    have htpos : 0 < t := lt_of_le_of_ne ht.1 hnot
    have hs : t / h ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos htpos hh
      · exact (div_lt_one hh).2 ht.2
    have hinner : HasDerivAt (fun u : ℝ => u / h) h⁻¹ t := by
      simpa [one_div] using (hasDerivAt_id t).div_const h
    have hcomp := (hinterior (t / h) hs).scomp t hinner
    have htime : h * (t / h) = t := by
      field_simp
    have hderiv : h⁻¹ • (h • V (h * (t / h)) (y (t / h))) =
        V t (y (t / h)) := by
      rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul, htime]
    have hcomp' : HasDerivAt (fun u : ℝ => y (u / h))
        (h⁻¹ • (h • V (h * (t / h)) (y (t / h)))) t := by
      simpa only [Function.comp_def] using hcomp
    exact hcomp'.congr_deriv hderiv |>.hasDerivWithinAt

/-- The implicit Picard paths solve the rescaled ODE on the interior of the unit interval. -/
theorem exists_analytic_scaledPicard_segment
    {f : P × ℝ × X → X} {q₀ : P × ℝ × X} (hf : AnalyticAt ℝ f q₀) :
    ∃ (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X)
      (g : ((P × X) × ℝ) → UnitIntervalPath X),
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ),
        scaledPicardResidual N (a, g a) = 0 ∧
        HasDerivWithinAt
          (fun t => (q₀.2.2 + a.1.2) + g a (Set.projIcc 0 1 zero_le_one t))
          (a.2 • f (q₀ + scaledPicardInput (a, g a)
            ⟨0, ⟨le_rfl, by norm_num⟩⟩)) (Set.Ici 0) 0 ∧
        ∀ (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1),
          HasDerivAt (fun t => (q₀.2.2 + a.1.2) +
            g a (Set.projIcc 0 1 zero_le_one t))
            (a.2 • f (q₀ + scaledPicardInput (a, g a)
              ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩⟩)) s := by
  obtain ⟨N, g, hN, hNmap, hg, hgzero, hroot⟩ := exists_analytic_picard_path hf
  have hactual := eventually_scaledPicard_path_map_eq hNmap hg hgzero
  refine ⟨N, g, hg, hgzero, ?_⟩
  filter_upwards [hroot, hactual] with a hroot hactual
  have hpath : g a = a.2 • unitIntervalIntegral (N (scaledPicardInput (a, g a))) :=
    sub_eq_zero.mp (by simpa [scaledPicardResidual] using hroot)
  have hstart := hasDerivWithinAt_scaledPicardSegment_start N g a hroot hactual
  refine ⟨hroot, hstart, ?_⟩
  intro s hs
  let si : Set.Icc (0 : ℝ) 1 :=
    ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩⟩
  have hderiv := hasDerivAt_unitIntervalIntegral_extension
    (N (scaledPicardInput (a, g a))) (g a) a.2 hpath hs
  have hstate : HasDerivAt
      (fun t => (q₀.2.2 + a.1.2) + g a (Set.projIcc 0 1 zero_le_one t))
      (a.2 • N (scaledPicardInput (a, g a)) si) s := by
    exact hderiv.const_add (q₀.2.2 + a.1.2)
  apply hstate.congr_deriv
  exact congrArg (fun x => a.2 • x) (hactual si)

/-- The endpoint selected by a scaled Picard path, including its initial-state increment. -/
def scaledPicardEndpoint (q₀ : P × ℝ × X)
    (g : ((P × X) × ℝ) → UnitIntervalPath X) : ((P × X) × ℝ) → X :=
  fun a => q₀.2.2 + a.1.2 + g a ⟨1, by norm_num⟩

/-- A positive-duration analytic Picard segment is a solution on its actual time interval, and its
terminal value is the analytic endpoint map. -/
theorem exists_analytic_actualTime_picard_segment
    {f : P × ℝ × X → X} {q₀ : P × ℝ × X} (hf : AnalyticAt ℝ f q₀) :
    ∃ (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X)
      (g : ((P × X) × ℝ) → UnitIntervalPath X),
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ),
        scaledPicardResidual N (a, g a) = 0 ∧
        ∀ (hh : 0 < a.2),
          (∀ t ∈ Set.Ico (0 : ℝ) a.2,
            HasDerivWithinAt
              (fun u => q₀.2.2 + a.1.2 +
                g a (Set.projIcc 0 1 zero_le_one (u / a.2)))
              (f (q₀.1 + a.1.1, q₀.2.1 + t,
                q₀.2.2 + a.1.2 +
                  g a (Set.projIcc 0 1 zero_le_one (t / a.2))))
              (Set.Ici t) t) ∧
          scaledPicardEndpoint q₀ g a =
            q₀.2.2 + a.1.2 +
              g a (Set.projIcc 0 1 zero_le_one (a.2 / a.2)) := by
  obtain ⟨N, g, hg, hgzero, hsegment⟩ := exists_analytic_scaledPicard_segment hf
  refine ⟨N, g, hg, hgzero, ?_⟩
  filter_upwards [hsegment] with a ⟨hroot, hstart, hinterior⟩
  refine ⟨hroot, ?_⟩
  intro hh
  let y : ℝ → X := fun s => q₀.2.2 + a.1.2 +
    g a (Set.projIcc 0 1 zero_le_one s)
  let V : ℝ → X → X := fun t x => f (q₀.1 + a.1.1, q₀.2.1 + t, x)
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  have hzero_proj : Set.projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) = s₀ :=
    Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
      (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, by norm_num⟩)
  have hinput_zero : q₀ + scaledPicardInput (a, g a) s₀ =
      (q₀.1 + a.1.1, q₀.2.1, y 0) := by
    ext <;> simp [scaledPicardInput_apply, y, hzero_proj, s₀, add_assoc] <;> rfl
  have hstart' : HasDerivWithinAt y (a.2 • V 0 (y 0)) (Set.Ici 0) 0 := by
    change HasDerivWithinAt y _ (Set.Ici 0) 0 at hstart
    rw [hinput_zero] at hstart
    simpa [V] using hstart
  have hinterior' : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt y (a.2 • V (a.2 * s) (y s)) s := by
    intro s hs
    let si : Set.Icc (0 : ℝ) 1 := ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩⟩
    have hsi : Set.projIcc (0 : ℝ) 1 zero_le_one s = si :=
      Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one) si.2
    have hinput : q₀ + scaledPicardInput (a, g a) si =
        (q₀.1 + a.1.1, q₀.2.1 + a.2 * s, y s) := by
      ext <;> simp [scaledPicardInput_apply, y, hsi, si, add_assoc]
    have h := hinterior s hs
    change HasDerivAt y _ s at h
    rw [hinput] at h
    simpa [V] using h
  have hderiv := hasDerivWithinAt_reparameterize_scaledPicardSegment hh hstart' hinterior'
  refine ⟨?_, ?_⟩
  · intro t ht
    simpa [y, V] using hderiv t ht
  · have hdiv : a.2 / a.2 = 1 := div_self (ne_of_gt hh)
    rw [scaledPicardEndpoint, hdiv]
    rw [Set.projIcc_of_mem (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
      (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, le_rfl⟩)]

/-- A real-analytic map is Lipschitz on some open ball around each point. -/
theorem exists_lipschitzOnWith_ball_of_analyticAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ (r : ℝ), 0 < r ∧ ∃ K : NNReal,
      LipschitzOnWith K f (Metric.ball x r) := by
  obtain ⟨K, s, hs, hLip⟩ := hf.contDiffAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, K, hLip.mono hball⟩

/-- At zero parameter, state, and duration increment, the endpoint is the initial state. -/
theorem scaledPicardEndpoint_at_zero
    {q₀ : P × ℝ × X} {g : ((P × X) × ℝ) → UnitIntervalPath X}
    (hgzero : g 0 = 0) :
    scaledPicardEndpoint q₀ g 0 = q₀.2.2 := by
  simp [scaledPicardEndpoint, hgzero]

end Hilbert16.Flows
