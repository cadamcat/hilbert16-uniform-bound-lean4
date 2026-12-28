import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Pending.FlowDeriv
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.BKernel.Passage
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.EndBounds
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.ProfileBounds
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedVariation
import Hilbert16.TerminalAnnuli.ScalarExistence
import Hilbert16.TerminalModels.BoundedActionTime
/-!
# The residual additive kernel of a room and its certificate
-/
-- Contains passages from `OAI/Geometry/SplitTangent/TensorVanishing.lean` (openai/math, Apache-2.0), changed.
noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Blueprint.Packages
open Hilbert16.TerminalAnnuli
open scoped Topology NNReal Classical

/- The admitted box is the kernel domain. A passage is a scalar solution of the
residual field; fast-profile decay and a Schwarz bound on the layers keep it
inside half the state disk. Analytic dependence of that passage is the transfer,
and the variational equation makes the input derivative nonzero. -/

private theorem rpow_analyticAt_of_pos {t : ℝ} (ht : 0 < t) (q : ℝ) :
    AnalyticAt ℝ (fun x => Real.rpow x q) t := by
  have ha : AnalyticAt ℝ (fun x => Real.exp (Real.log x * q)) t :=
    analyticAt_rexp.comp ((analyticAt_log ht).mul analyticAt_const)
  apply ha.congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  exact (Real.rpow_def_of_pos hx q).symm

private theorem analyticAt_of_forall_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (h : ∀ y, f y = g y) : AnalyticAt ℝ g x :=
  (funext h) ▸ hf

private theorem analyticAt_comp_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : F → G} {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (hφ : AnalyticAt ℝ φ (f x)) :
    AnalyticAt ℝ (fun y => φ (f y)) x :=
  (funext fun _ => Function.comp_apply) ▸ AnalyticAt.comp hφ hf

private theorem barrier_deriv (L C t : ℝ) :
    HasDerivAt
      (fun s => 4 * C * (1 - Real.exp (-(L * s) / 4)) +
        4 * C * (Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4)))
      (L * C * (Real.exp (-(L * t) / 4) + Real.exp (-(L * (1 - t)) / 4))) t := by
  have hmul : HasDerivAt (fun s : ℝ => L * s) (L * (1 : ℝ)) t :=
    (hasDerivAt_id t).const_mul L
  have hneg : HasDerivAt (fun s : ℝ => -(L * s)) (-(L * (1 : ℝ))) t := hmul.neg
  have hdiv : HasDerivAt (fun s : ℝ => -(L * s) / 4) ((-(L * (1 : ℝ))) / 4) t :=
    hneg.div_const 4
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(L * s) / 4))
      (Real.exp (-(L * t) / 4) * ((-(L * (1 : ℝ))) / 4)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(L * t) / 4)).comp t hdiv
  have hsub : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(L * s) / 4))
      ((0 : ℝ) - Real.exp (-(L * t) / 4) * ((-(L * (1 : ℝ))) / 4)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hA : HasDerivAt (fun s : ℝ => 4 * C * (1 - Real.exp (-(L * s) / 4)))
      (4 * C * ((0 : ℝ) - Real.exp (-(L * t) / 4) * ((-(L * (1 : ℝ))) / 4))) t :=
    hsub.const_mul (4 * C)
  have hid : HasDerivAt (fun s : ℝ => 1 - s) ((0 : ℝ) - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hL : HasDerivAt (fun s : ℝ => L * (1 - s)) (L * ((0 : ℝ) - 1)) t :=
    hid.const_mul L
  have hN : HasDerivAt (fun s : ℝ => -(L * (1 - s))) (-(L * ((0 : ℝ) - 1))) t := hL.neg
  have hD : HasDerivAt (fun s : ℝ => -(L * (1 - s)) / 4)
      ((-(L * ((0 : ℝ) - 1))) / 4) t := hN.div_const 4
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-(L * (1 - s)) / 4))
      (Real.exp (-(L * (1 - t)) / 4) * ((-(L * ((0 : ℝ) - 1))) / 4)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(L * (1 - t)) / 4)).comp t hD
  have hS : HasDerivAt
      (fun s : ℝ => Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4))
      (Real.exp (-(L * (1 - t)) / 4) * ((-(L * ((0 : ℝ) - 1))) / 4)) t :=
    hE.sub_const _
  have hB : HasDerivAt
      (fun s : ℝ => 4 * C * (Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4)))
      (4 * C * (Real.exp (-(L * (1 - t)) / 4) * ((-(L * ((0 : ℝ) - 1))) / 4))) t :=
    hS.const_mul (4 * C)
  convert hA.add hB using 1
  ring

/-! ## Analytic dependence of ODE solutions

The transfer of a residual additive passage is analytic in the room argument. The proof is a
self-contained copy of the local analytic-flow construction: a Volterra integral operator on
continuous paths over the unit interval, the scaled Picard equation solved by the analytic
implicit function theorem, chaining of the resulting local analytic flows along a compact
trajectory, and uniqueness of solutions of analytic time-dependent fields. -/

section AnalyticFlowChain

open MeasureTheory ContinuousMap
open scoped Topology ContinuousMap NNReal

namespace LocalAnalyticFlows

section PathMap

universe uK uE uF

variable {K : Type uK} [TopologicalSpace K] [CompactSpace K]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply a continuous multilinear map pointwise to continuous paths. -/
private def pointwiseMultilinear {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun v := ⟨fun s => p (fun i => v i s), p.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i a b := by
    ext s
    have he (w : C(K, E)) :
        (fun j => Function.update v i w j s) = Function.update (fun j => v j s) i (w s) := by
      funext j
      by_cases h : j = i <;> simp [h]
    simpa only [ContinuousMap.coe_mk, ContinuousMap.add_apply, he] using
      p.map_update_add (fun j => v j s) i (a s) (b s)
  map_update_smul' v i a b := by
    ext s
    have he (w : C(K, E)) :
        (fun j => Function.update v i w j s) = Function.update (fun j => v j s) i (w s) := by
      funext j
      by_cases h : j = i <;> simp [h]
    simpa only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, he] using
      p.map_update_smul (fun j => v j s) i a (b s)

private lemma pointwiseMultilinear_bound {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (v : Fin n → C(K, E)) :
    ‖pointwiseMultilinear (K := K) p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  change ‖p (fun i => v i s)‖ ≤ _
  exact p.le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm s))
    (norm_nonneg p))

/-- The bounded pointwise extension of a multilinear map to continuous paths. -/
private def pointwiseCoefficient {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) :=
  (pointwiseMultilinear (K := K) p).mkContinuous ‖p‖ (pointwiseMultilinear_bound p)

@[simp] theorem pointwiseCoefficient_apply {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (v : Fin n → C(K, E)) (s : K) :
    pointwiseCoefficient (K := K) p v s = p (fun i => v i s) := rfl

private lemma pointwiseCoefficient_norm {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ‖pointwiseCoefficient (K := K) p‖ ≤ ‖p‖ :=
  (pointwiseMultilinear (K := K) p).mkContinuous_norm_le (norm_nonneg p)
    (pointwiseMultilinear_bound p)

/-- Lift a formal multilinear series to a series on continuous paths. -/
private def pointwiseSeries (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(K, E) C(K, F) :=
  fun n => pointwiseCoefficient (K := K) (p n)

private lemma pointwiseSeries_radius (p : FormalMultilinearSeries ℝ E F) :
    p.radius ≤ (pointwiseSeries (K := K) p).radius := by
  apply iSup_le
  intro r
  apply iSup_le
  intro C
  apply iSup_le
  intro h
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  exact (mul_le_mul_of_nonneg_right
    (pointwiseCoefficient_norm (K := K) (p n)) (by positivity)).trans (h n)

private lemma pointwiseSeries_sum [CompleteSpace F]
    {p : FormalMultilinearSeries ℝ E F} {v : C(K, E)}
    (hv : v ∈ Metric.eball 0 p.radius) (s : K) :
    (pointwiseSeries (K := K) p).sum v s = p.sum (v s) := by
  have hv' : v ∈ Metric.eball 0 (pointwiseSeries (K := K) p).radius :=
    Metric.eball_subset_eball (pointwiseSeries_radius (K := K) p) hv
  have h := ((pointwiseSeries (K := K) p).hasSum hv').mapL
    (ContinuousMap.evalCLM ℝ s)
  simpa only [ContinuousMap.evalCLM_apply, pointwiseSeries, pointwiseCoefficient_apply,
    FormalMultilinearSeries.sum] using h.tsum_eq.symm

variable [CompleteSpace F]

/-- A real analytic map acts analytically on continuous paths near a constant path. -/
private theorem exists_analytic_path_map {f : E → F} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ N : C(K, E) → C(K, F), AnalyticAt ℝ N 0 ∧
      ∀ᶠ v in 𝓝 (0 : C(K, E)), ∀ s, N v s = f (x₀ + v s) := by
  obtain ⟨p, r, hp⟩ := hf
  let N : C(K, E) → C(K, F) := (pointwiseSeries (K := K) p).sum
  have hr : 0 < (pointwiseSeries (K := K) p).radius :=
    hp.r_pos.trans_le (hp.r_le.trans (pointwiseSeries_radius (K := K) p))
  refine ⟨N, (pointwiseSeries (K := K) p).hasFPowerSeriesOnBall hr |>.analyticAt, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : C(K, E)) hp.r_pos] with v hv
  intro (s : K)
  have hvs : v s ∈ Metric.eball (0 : E) r := by
    simp only [Metric.mem_eball, edist_zero_right] at hv ⊢
    have hn : ‖v s‖₊ ≤ ‖v‖₊ := v.norm_coe_le_norm s
    have hn' : (‖v s‖₊ : ENNReal) ≤ (‖v‖₊ : ENNReal) := ENNReal.coe_le_coe.mpr hn
    exact lt_of_le_of_lt hn' hv
  exact (pointwiseSeries_sum (K := K) (p := p)
    (Metric.eball_subset_eball hp.r_le hv) s).trans (hp.sum hvs).symm
end PathMap

section Picard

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
private def intervalIntegralOperator (a b : ℝ) (hab : a ≤ b) :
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
private theorem norm_intervalIntegralOperator_le (a b : ℝ) (hab : a ≤ b) :
    ‖intervalIntegralOperator (E := E) a b hab‖ ≤ b - a := by
  rw [intervalIntegralOperator]
  exact LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr hab) _

omit [CompleteSpace E] in
@[simp]
private theorem intervalIntegralOperator_apply (a b : ℝ) (hab : a ≤ b)
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalIntegralOperator a b hab f t =
      ∫ s in a..t, f (Set.projIcc a b hab s) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  rw [intervalIntegralOperator]
  rfl

/-- Volterra integration on the unit interval. -/
private def unitIntervalIntegral :
    C(Set.Icc (0 : ℝ) 1, E) →L[ℝ] C(Set.Icc (0 : ℝ) 1, E) :=
  intervalIntegralOperator 0 1 zero_le_one
omit [CompleteSpace E] in
@[simp]
private theorem unitIntervalIntegral_apply (f : C(Set.Icc (0 : ℝ) 1, E))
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
private theorem exists_analytic_implicit_section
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

private abbrev UnitIntervalPath (E : Type*) [TopologicalSpace E] := C(Set.Icc (0 : ℝ) 1, E)

/-- On the interior of the unit interval, the constant extension of a Volterra integral has the
integrand as its derivative. -/
private theorem hasDerivAt_unitIntervalIntegral_extension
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
private theorem hasDerivWithinAt_unitIntervalIntegral_extension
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
private def scaledPicardInputLinearMap :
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
private def scaledPicardInput :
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
private theorem scaledPicardInput_apply (a : (P × X) × ℝ) (u : UnitIntervalPath X)
    (s : Set.Icc (0 : ℝ) 1) :
    scaledPicardInput (a, u) s = (a.1.1, a.2 * (s : ℝ), a.1.2 + u s) := rfl

/-- The residual equation for a Picard path over a rescaled unit interval. -/
private def scaledPicardResidual (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X) :
    (((P × X) × ℝ) × UnitIntervalPath X) → UnitIntervalPath X := fun z =>
  z.2 - z.1.2 • unitIntervalIntegral (N (scaledPicardInput z))

/-- The scaled Picard residual is analytic at zero whenever its vector-field path map is. -/
private theorem analyticAt_scaledPicardResidual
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
private theorem scaledPicardResidual_partialDerivative_isInvertible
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
private theorem exists_analytic_picard_path
    {f : P × ℝ × X → X} {q₀ : P × ℝ × X} (hf : AnalyticAt ℝ f q₀) :
    ∃ (N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X)
      (g : ((P × X) × ℝ) → UnitIntervalPath X),
      AnalyticAt ℝ N 0 ∧
      (∀ᶠ v in 𝓝 (0 : UnitIntervalPath (P × ℝ × X)), ∀ s,
        N v s = f (q₀ + v s)) ∧
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), scaledPicardResidual N (a, g a) = 0 := by
  obtain ⟨N, hN, hNmap⟩ :=
    exists_analytic_path_map (K := Set.Icc (0 : ℝ) 1) hf
  have hres : AnalyticAt ℝ (scaledPicardResidual N) 0 := analyticAt_scaledPicardResidual hN
  have hinv := scaledPicardResidual_partialDerivative_isInvertible hN
  have hzero : scaledPicardResidual N 0 = 0 := by
    simp [scaledPicardResidual]
  obtain ⟨g, hg, hgzero, hroot⟩ :=
    exists_analytic_implicit_section hres hinv hzero
  exact ⟨N, g, hN, hNmap, hg, hgzero, hroot⟩

/-- The implicit correction paths stay in the neighborhood where the path map agrees with the
original vector field. -/
private theorem eventually_scaledPicard_path_map_eq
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
private theorem eventually_scaledPicardInput_path_mem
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
private theorem hasDerivWithinAt_scaledPicardSegment_start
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
private theorem hasDerivWithinAt_reparameterize_scaledPicardSegment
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
private theorem exists_analytic_scaledPicard_segment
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
private def scaledPicardEndpoint (q₀ : P × ℝ × X)
    (g : ((P × X) × ℝ) → UnitIntervalPath X) : ((P × X) × ℝ) → X :=
  fun a => q₀.2.2 + a.1.2 + g a ⟨1, by norm_num⟩

/-- A positive-duration analytic Picard segment is a solution on its actual time interval, and its
terminal value is the analytic endpoint map. -/
private theorem exists_analytic_actualTime_picard_segment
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
private theorem exists_lipschitzOnWith_ball_of_analyticAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ (r : ℝ), 0 < r ∧ ∃ K : NNReal,
      LipschitzOnWith K f (Metric.ball x r) := by
  obtain ⟨K, s, hs, hLip⟩ := hf.contDiffAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, K, hLip.mono hball⟩

/-- The endpoint of the local Picard path depends analytically on parameters, initial state, and
duration. -/
private theorem analyticAt_scaledPicardEndpoint
    {q₀ : P × ℝ × X} {g : ((P × X) × ℝ) → UnitIntervalPath X}
    (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (scaledPicardEndpoint q₀ g) 0 := by
  let s₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hfst : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.1) 0 := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun a : P × X => a.2) 0 := analyticAt_snd
  have hdx : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.1.2) 0 :=
    hsnd.comp_of_eq hfst rfl
  have hevalCLM : AnalyticAt ℝ
      (ContinuousMap.evalCLM ℝ s₁ : UnitIntervalPath X →L[ℝ] X) (g 0) :=
    (ContinuousMap.evalCLM ℝ s₁ : UnitIntervalPath X →L[ℝ] X).analyticAt (g 0)
  have heval : AnalyticAt ℝ (fun a : (P × X) × ℝ => g a s₁) 0 := by
    exact hevalCLM.comp_of_eq hg rfl
  change AnalyticAt ℝ
    (fun a : (P × X) × ℝ => q₀.2.2 + a.1.2 + g a s₁) 0
  exact ((analyticAt_const (v := q₀.2.2) (x := (0 : (P × X) × ℝ))).add hdx).add heval

/-- At zero parameter, state, and duration increment, the endpoint is the initial state. -/
private theorem scaledPicardEndpoint_at_zero
    {q₀ : P × ℝ × X} {g : ((P × X) × ℝ) → UnitIntervalPath X}
    (hgzero : g 0 = 0) :
    scaledPicardEndpoint q₀ g 0 = q₀.2.2 := by
  simp [scaledPicardEndpoint, hgzero]
end Picard

section LocalFlow

universe uP uX

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A joint Lipschitz bound restricts to the state slice at a fixed time. -/
private theorem lipschitzOnWith_time_slice {F : ℝ × X → X} {K : NNReal} {q : ℝ × X} {r : ℝ}
    (hLip : LipschitzOnWith K F (ball q r)) (t : ℝ) :
    LipschitzOnWith K (fun x => F (t, x)) {x | (t, x) ∈ ball q r} := by
  intro x hx y hy
  simpa [Prod.edist_eq] using hLip hx hy

/-- Local uniqueness to the right for an analytic time-dependent field: two right solutions on a
closed interval with the same initial value agree. -/
private theorem eqOn_Icc_of_analytic_right {F : ℝ × X → X} {O : Set (ℝ × X)}
    (hF : AnalyticOnNhd ℝ F O) {a b : ℝ} {γ δ : ℝ → X}
    (hγc : ContinuousOn γ (Icc a b)) (hγO : ∀ t ∈ Icc a b, (t, γ t) ∈ O)
    (hγ' : ∀ t ∈ Ico a b, HasDerivWithinAt γ (F (t, γ t)) (Ici t) t)
    (hδc : ContinuousOn δ (Icc a b))
    (hδ' : ∀ t ∈ Ico a b, HasDerivWithinAt δ (F (t, δ t)) (Ici t) t)
    (h : γ a = δ a) : EqOn γ δ (Icc a b) := by
  let s : Set ℝ := {t | γ t = δ t}
  have hclosed : IsClosed (s ∩ Icc a b) := by
    have hpair : ContinuousOn (fun t => (γ t, δ t)) (Icc a b) := hγc.prodMk hδc
    have hc := hpair.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_diagonal (X := X))
    have heq : s ∩ Icc a b = Icc a b ∩ (fun t => (γ t, δ t)) ⁻¹' diagonal X := by
      ext t
      simp [s, and_comm]
    rw [heq]
    exact hc
  have hgt : ∀ x ∈ s ∩ Ico a b, s ∈ 𝓝[>] x := by
    rintro x ⟨hx, hxI⟩
    have hxIcc : x ∈ Icc a b := Ico_subset_Icc_self hxI
    obtain ⟨r, hr, K, hLip⟩ := exists_lipschitzOnWith_ball_of_analyticAt (hF _ (hγO x hxIcc))
    have hγw : ContinuousWithinAt (fun t => (t, γ t)) (Icc a b) x :=
      continuousWithinAt_id.prodMk (hγc x hxIcc)
    have hδw : ContinuousWithinAt (fun t => (t, δ t)) (Icc a b) x :=
      continuousWithinAt_id.prodMk (hδc x hxIcc)
    obtain ⟨εγ, hεγ, hγball⟩ := Metric.continuousWithinAt_iff.mp hγw r hr
    obtain ⟨εδ, hεδ, hδball⟩ := Metric.continuousWithinAt_iff.mp hδw r hr
    let b' : ℝ := min b (x + min εγ εδ / 2)
    have hxb' : x < b' := by
      apply lt_min hxI.2
      have : 0 < min εγ εδ := lt_min hεγ hεδ
      linarith
    have hb'b : b' ≤ b := min_le_left _ _
    have hsub : Icc x b' ⊆ Icc a b := Icc_subset_Icc hxIcc.1 hb'b
    have hnear : ∀ t ∈ Icc x b', dist t x < εγ ∧ dist t x < εδ := by
      intro t ht
      have h1 : t ≤ x + min εγ εδ / 2 := ht.2.trans (min_le_right _ _)
      have h2 : 0 < min εγ εδ := lt_min hεγ hεδ
      have hdist : dist t x = t - x := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      rw [hdist]
      constructor <;> linarith [min_le_left εγ εδ, min_le_right εγ εδ]
    let S : ℝ → Set X := fun t => {y | (t, y) ∈ ball (x, γ x) r}
    have hEq : EqOn γ δ (Icc x b') := by
      apply ODE_solution_unique_of_mem_Icc_right (v := fun t y => F (t, y)) (s := S) (K := K)
      · intro t _
        exact lipschitzOnWith_time_slice hLip t
      · exact hγc.mono hsub
      · intro t ht
        exact hγ' t ⟨(hsub (Ico_subset_Icc_self ht)).1, lt_of_lt_of_le ht.2 hb'b⟩
      · intro t ht
        have htI := Ico_subset_Icc_self ht
        exact hγball (hsub htI) (hnear t htI).1
      · exact hδc.mono hsub
      · intro t ht
        exact hδ' t ⟨(hsub (Ico_subset_Icc_self ht)).1, lt_of_lt_of_le ht.2 hb'b⟩
      · intro t ht
        have htI := Ico_subset_Icc_self ht
        have hd := hδball (hsub htI) (hnear t htI).2
        have hx' : (x, δ x) = (x, γ x) := by rw [hx]
        change (t, δ t) ∈ ball (x, γ x) r
        rw [← hx']
        exact hd
      · exact hx
    apply mem_of_superset (Ioo_mem_nhdsGT hxb')
    intro t ht
    exact hEq (Ioo_subset_Icc_self ht)
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin h hgt
  intro t ht
  exact hsub ht

/-- Uniqueness on an open interval for an analytic time-dependent field. -/
private theorem eqOn_Ioo_of_analytic {F : ℝ × X → X} {O : Set (ℝ × X)}
    (hF : AnalyticOnNhd ℝ F O) {a b t₁ : ℝ} {γ δ : ℝ → X}
    (hγ : ∀ t ∈ Ioo a b, (t, γ t) ∈ O ∧ HasDerivAt γ (F (t, γ t)) t)
    (hδ : ∀ t ∈ Ioo a b, (t, δ t) ∈ O ∧ HasDerivAt δ (F (t, δ t)) t)
    (ht₁ : t₁ ∈ Ioo a b) (h : γ t₁ = δ t₁) : EqOn γ δ (Ioo a b) := by
  have hloc : ∀ t ∈ Ioo a b, γ t = δ t → γ =ᶠ[𝓝 t] δ := by
    intro t ht heq
    obtain ⟨r, hr, K, hLip⟩ := exists_lipschitzOnWith_ball_of_analyticAt (hF _ (hγ t ht).1)
    let S : ℝ → Set X := fun u => {y | (u, y) ∈ ball (t, γ t) r}
    have hIoo : ∀ᶠ u in 𝓝 t, u ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have hγc : ContinuousAt (fun u => (u, γ u)) t :=
      continuousAt_id.prodMk (hγ t ht).2.continuousAt
    have hδc : ContinuousAt (fun u => (u, δ u)) t :=
      continuousAt_id.prodMk (hδ t ht).2.continuousAt
    have hγb : ∀ᶠ u in 𝓝 t, (u, γ u) ∈ ball (t, γ t) r :=
      hγc.eventually (ball_mem_nhds _ hr)
    have hδb : ∀ᶠ u in 𝓝 t, (u, δ u) ∈ ball (t, δ t) r :=
      hδc.eventually (ball_mem_nhds _ hr)
    apply ODE_solution_unique_of_eventually (v := fun u y => F (u, y)) (s := S) (K := K)
    · exact Eventually.of_forall fun u => lipschitzOnWith_time_slice hLip u
    · filter_upwards [hIoo, hγb] with u hu hub
      exact ⟨(hγ u hu).2, hub⟩
    · filter_upwards [hIoo, hδb] with u hu hub
      refine ⟨(hδ u hu).2, ?_⟩
      change (u, δ u) ∈ ball (t, γ t) r
      rw [heq]
      exact hub
    · exact heq
  let U : Set ℝ := {t | γ =ᶠ[𝓝 t] δ}
  have hUopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ht => ht.eventuallyEq_nhds
  have hcont : ContinuousOn (fun t => (γ t, δ t)) (Ioo a b) := fun t ht =>
    ((hγ t ht).2.continuousAt.prodMk (hδ t ht).2.continuousAt).continuousWithinAt
  let W : Set ℝ := Ioo a b ∩ (fun t => (γ t, δ t)) ⁻¹' (diagonal X)ᶜ
  have hWopen : IsOpen W :=
    hcont.isOpen_inter_preimage isOpen_Ioo (isClosed_diagonal (X := X)).isOpen_compl
  have hcover : Ioo a b ⊆ U ∪ W := by
    intro t ht
    by_cases heq : γ t = δ t
    · exact Or.inl (hloc t ht heq)
    · exact Or.inr ⟨ht, heq⟩
  have hdisj : Disjoint U W := by
    rw [Set.disjoint_left]
    intro t htU htW
    exact htW.2 htU.eq_of_nhds
  have hsub := isPreconnected_Ioo.subset_left_of_subset_union hUopen hWopen hdisj hcover
    ⟨t₁, ht₁, hloc t₁ ht₁ h⟩
  intro t ht
  exact (hsub ht).eq_of_nhds

/-- The time-state slice of an analytic parameter-time-state field at a fixed parameter. -/
private theorem analyticOnNhd_slice {f : P × ℝ × X → X} {S : Set (P × ℝ × X)}
    (hf : AnalyticOnNhd ℝ f S) (p : P) :
    AnalyticOnNhd ℝ (fun q : ℝ × X => f (p, q.1, q.2)) {q | (p, q.1, q.2) ∈ S} := by
  intro q hq
  have hin : AnalyticAt ℝ (fun q : ℝ × X => (p, q.1, q.2)) q :=
    analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
  exact AnalyticAt.comp (g := f) (f := fun q : ℝ × X => (p, q.1, q.2)) (hf _ hq) hin

/-- The shifted time-state slice of an analytic parameter-time-state field. -/
private theorem analyticOnNhd_slice_shift {f : P × ℝ × X → X} {S : Set (P × ℝ × X)}
    (hf : AnalyticOnNhd ℝ f S) (p : P) (t₀ : ℝ) :
    AnalyticOnNhd ℝ (fun q : ℝ × X => f (p, t₀ + q.1, q.2))
      {q | (p, t₀ + q.1, q.2) ∈ S} := by
  intro q hq
  have hin : AnalyticAt ℝ (fun q : ℝ × X => (p, t₀ + q.1, q.2)) q :=
    analyticAt_const.prod ((analyticAt_const.add analyticAt_fst).prod analyticAt_snd)
  exact AnalyticAt.comp (g := f) (f := fun q : ℝ × X => (p, t₀ + q.1, q.2)) (hf _ hq) hin

/-- The endpoint of the scaled Picard path is analytic wherever the path family is. -/
private theorem analyticAt_scaledPicardEndpoint_of {q₀ : P × ℝ × X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ} (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (scaledPicardEndpoint q₀ g) a := by
  let s₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hfst : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.1) a := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun b : P × X => b.2) a.1 := analyticAt_snd
  have hdx : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.1.2) a :=
    hsnd.comp_of_eq hfst rfl
  have hevalCLM : AnalyticAt ℝ
      (ContinuousMap.evalCLM ℝ s₁ : UnitIntervalPath X →L[ℝ] X) (g a) :=
    (ContinuousMap.evalCLM ℝ s₁ : UnitIntervalPath X →L[ℝ] X).analyticAt (g a)
  have heval : AnalyticAt ℝ (fun a : (P × X) × ℝ => g a s₁) a :=
    hevalCLM.comp_of_eq hg rfl
  change AnalyticAt ℝ (fun a : (P × X) × ℝ => q₀.2.2 + a.1.2 + g a s₁) a
  exact ((analyticAt_const (v := q₀.2.2) (x := a)).add hdx).add heval

/-- A Picard path solving the scaled residual equation is the scaled Volterra integral. -/
private theorem scaledPicard_path_eq {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ}
    (hroot : scaledPicardResidual N (a, g a) = 0) :
    g a = a.2 • unitIntervalIntegral (N (scaledPicardInput (a, g a))) :=
  sub_eq_zero.mp (by simpa [scaledPicardResidual] using hroot)

/-- A Picard path solving the scaled residual equation starts at zero. -/
private theorem scaledPicard_path_zero {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ}
    (hroot : scaledPicardResidual N (a, g a) = 0) :
    g a ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := by
  rw [scaledPicard_path_eq hroot, ContinuousMap.smul_apply, unitIntervalIntegral_apply]
  simp

/-- A Picard path of zero duration vanishes. -/
private theorem scaledPicard_path_of_duration_zero
    {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ}
    (hroot : scaledPicardResidual N (a, g a) = 0) (ha : a.2 = 0) : g a = 0 := by
  rw [scaledPicard_path_eq hroot, ha, zero_smul]

/-- Coordinates of a point of the scaled Picard input path. -/
private theorem add_scaledPicardInput_eq (q₀ : P × ℝ × X) (a : (P × X) × ℝ) (u : UnitIntervalPath X)
    (σ : Set.Icc (0 : ℝ) 1) :
    q₀ + scaledPicardInput (a, u) σ = (q₀.1 + a.1.1, q₀.2.1 + a.2 * σ, q₀.2.2 + a.1.2 + u σ) := by
  rw [scaledPicardInput_apply]
  ext <;> simp [add_assoc]

/-- The normalized time of an actual time in a positive-duration segment. -/
private theorem coe_projIcc_div {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 h) :
    h * (Set.projIcc (0 : ℝ) 1 zero_le_one (t / h) : ℝ) = t := by
  have hmem : t / h ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hh.le, (div_le_one hh).2 ht.2⟩
  rw [Set.projIcc_of_mem (h := zero_le_one) hmem]
  field_simp

/-- Real-analytic dependence of local solutions: near each point of the domain, the solution
starting from a nearby initial state at the base time is analytic in the parameter, the initial
state and the elapsed time, for elapsed times in a fixed symmetric interval. -/
private theorem exists_local_analytic_flow {f : P × ℝ × X → X} {S : Set (P × ℝ × X)}
    (hS : IsOpen S) (hf : AnalyticOnNhd ℝ f S) {q₀ : P × ℝ × X} (hq₀ : q₀ ∈ S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ Ψ : (P × X) × ℝ → X,
      AnalyticOnNhd ℝ Ψ (ball (q₀.1, q₀.2.2) ρ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ w ∈ ball (q₀.1, q₀.2.2) ρ, Ψ (w, 0) = w.2) ∧
      ∀ w ∈ ball (q₀.1, q₀.2.2) ρ, ∀ s ∈ Ioo (-ρ) ρ,
        (w.1, q₀.2.1 + s, Ψ (w, s)) ∈ S ∧
        HasDerivAt (fun u => Ψ (w, u)) (f (w.1, q₀.2.1 + s, Ψ (w, s))) s := by
  obtain ⟨N, g, hg, hg0, hev⟩ := exists_analytic_actualTime_picard_segment (hf q₀ hq₀)
  let E := scaledPicardEndpoint q₀ g
  have hE0 : E 0 = q₀.2.2 := scaledPicardEndpoint_at_zero hg0
  have hgev : ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), AnalyticAt ℝ g a := hg.eventually_analyticAt
  have hpath := eventually_scaledPicardInput_path_mem hg hg0 hS hq₀
  have hEmem : ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), (q₀.1 + a.1.1, q₀.2.1 + a.2, E a) ∈ S := by
    have hEc : ContinuousAt E 0 :=
      (analyticAt_scaledPicardEndpoint_of (q₀ := q₀) hg).continuousAt
    have hc : ContinuousAt (fun a : (P × X) × ℝ => (q₀.1 + a.1.1, q₀.2.1 + a.2, E a)) 0 :=
      (continuousAt_const.add (continuous_fst.comp continuous_fst).continuousAt).prodMk
        ((continuousAt_const.add continuous_snd.continuousAt).prodMk hEc)
    have hmem : S ∈ 𝓝 ((fun a : (P × X) × ℝ => (q₀.1 + a.1.1, q₀.2.1 + a.2, E a)) 0) := by
      have hval : (fun a : (P × X) × ℝ => (q₀.1 + a.1.1, q₀.2.1 + a.2, E a)) 0 = q₀ := by
        simp [hE0]
      rw [hval]
      exact hS.mem_nhds hq₀
    exact hc.preimage_mem_nhds hmem
  obtain ⟨ρ, hρ, hgood⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hev.and (hgev.and (hpath.and hEmem)))
  let c : (P × X) × ℝ := ((q₀.1, q₀.2.2), 0)
  let Ψ : (P × X) × ℝ → X := fun ws => E (ws - c)
  have hA : ∀ w ∈ ball (q₀.1, q₀.2.2) ρ, ∀ s ∈ Ioo (-ρ) ρ,
      (w, s) - c ∈ ball (0 : (P × X) × ℝ) ρ := by
    intro w hw s hs
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, Prod.dist_eq]
    refine max_lt (by simpa [c] using hw) ?_
    simp only [c, Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨hs.1, hs.2⟩
  have hc1 : ∀ (w : P × X) (s : ℝ), q₀.1 + ((w, s) - c).1.1 = w.1 := by
    intro w s
    simp [c]
  have hc2 : ∀ (w : P × X) (s : ℝ), ((w, s) - c).1.2 = w.2 - q₀.2.2 := by
    intro w s
    simp [c]
  have hc3 : ∀ (w : P × X) (s : ℝ), ((w, s) - c).2 = s := by
    intro w s
    simp [c]
  have hΨan : AnalyticOnNhd ℝ Ψ (ball (q₀.1, q₀.2.2) ρ ×ˢ Ioo (-ρ) ρ) := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    have hEa : AnalyticAt ℝ E ((w, s) - c) :=
      analyticAt_scaledPicardEndpoint_of (hgood _ (hA w hw s hs)).2.1
    exact hEa.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  have hmem : ∀ w ∈ ball (q₀.1, q₀.2.2) ρ, ∀ s ∈ Ioo (-ρ) ρ,
      (w.1, q₀.2.1 + s, Ψ (w, s)) ∈ S := by
    intro w hw s hs
    have h := (hgood _ (hA w hw s hs)).2.2.2
    rw [hc1, hc3] at h
    exact h
  refine ⟨ρ, hρ, Ψ, hΨan, ?_, ?_⟩
  · intro w hw
    have hgood0 := hgood _ (hA w hw 0 ⟨by linarith, hρ⟩)
    have hzero : g ((w, 0) - c) = 0 :=
      scaledPicard_path_of_duration_zero hgood0.1.1 (hc3 w 0)
    change q₀.2.2 + ((w, 0) - c).1.2 + g ((w, 0) - c) ⟨1, _⟩ = w.2
    rw [hzero, hc2]
    simp
  intro w hw s hs
  refine ⟨hmem w hw s hs, ?_⟩
  let G : ℝ → X := fun u => Ψ (w, u)
  have hGan : AnalyticOnNhd ℝ G (Ioo (-ρ) ρ) := fun u hu =>
    (hΨan (w, u) ⟨hw, hu⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  let F : ℝ → X := fun u => f (w.1, q₀.2.1 + u, G u)
  have hFan : AnalyticOnNhd ℝ F (Ioo (-ρ) ρ) := fun u hu =>
    (hf _ (hmem w hw u hu)).comp_of_eq
      (analyticAt_const.prod ((analyticAt_const.add analyticAt_id).prod (hGan u hu))) rfl
  -- the path family through each positive duration
  have hseg : ∀ v ∈ Ioo 0 ρ,
      (∀ t ∈ Ico (0 : ℝ) v,
        HasDerivWithinAt
          (fun u => q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (u / v)))
          (f (w.1, q₀.2.1 + t, q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (t / v))))
          (Ici t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) v, (w.1, q₀.2.1 + t, q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (t / v))) ∈ S) ∧
      G v = q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (v / v)) ∧
      q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (0 / v)) = w.2 := by
    intro v hv
    have hvI : v ∈ Ioo (-ρ) ρ := ⟨by linarith [hv.1], hv.2⟩
    obtain ⟨⟨hroot, hact⟩, -, hpth, -⟩ := hgood _ (hA w hw v hvI)
    have hpos : 0 < ((w, v) - c).2 := by rw [hc3]; exact hv.1
    obtain ⟨hder, hend⟩ := hact hpos
    rw [hc3, hc1, hc2] at hder
    rw [hc3, hc2] at hend
    refine ⟨hder, ?_, hend, ?_⟩
    · intro t ht
      have h := hpth (Set.projIcc 0 1 zero_le_one (t / v))
      rw [add_scaledPicardInput_eq, hc1, hc2, hc3, coe_projIcc_div hv.1 ht] at h
      exact h
    · rw [zero_div, Set.projIcc_left]
      rw [scaledPicard_path_zero hroot]
      simp
  -- right derivatives at positive times
  have hposDeriv : ∀ u ∈ Ioo 0 ρ, deriv G u = F u := by
    intro u hu
    obtain ⟨s', hs'def⟩ : ∃ s' : ℝ, s' = (u + ρ) / 2 := ⟨_, rfl⟩
    have hs' : s' ∈ Ioo 0 ρ := ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
    have hus' : u < s' := by linarith [hu.2]
    obtain ⟨hder₂, hmem₂, -, hstart₂⟩ := hseg s' hs'
    let Y : ℝ → X := fun t => q₀.2.2 + (w.2 - q₀.2.2) +
      g ((w, s') - c) (Set.projIcc 0 1 zero_le_one (t / s'))
    have hGY : ∀ v ∈ Ioc 0 s', G v = Y v := by
      intro v hv
      have hvρ : v ∈ Ioo 0 ρ := ⟨hv.1, lt_of_le_of_lt hv.2 hs'.2⟩
      obtain ⟨hder₁, hmem₁, hend₁, hstart₁⟩ := hseg v hvρ
      have hEq := eqOn_Icc_of_analytic_right
        (F := fun q : ℝ × X => f (w.1, q₀.2.1 + q.1, q.2))
        (O := {q : ℝ × X | (w.1, q₀.2.1 + q.1, q.2) ∈ S})
        (analyticOnNhd_slice_shift hf w.1 q₀.2.1) (a := 0) (b := v)
        (γ := fun t => q₀.2.2 + (w.2 - q₀.2.2) +
          g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (t / v)))
        (δ := Y)
        (by
          apply Continuous.continuousOn
          exact continuous_const.add ((g ((w, v) - c)).continuous.comp
            (continuous_projIcc.comp (continuous_id.div_const v))))
        hmem₁ hder₁
        (by
          apply Continuous.continuousOn
          exact continuous_const.add ((g ((w, s') - c)).continuous.comp
            (continuous_projIcc.comp (continuous_id.div_const s'))))
        (fun t ht => hder₂ t ⟨ht.1, lt_of_lt_of_le ht.2 hv.2⟩)
        (hstart₁.trans hstart₂.symm)
      have h := hEq (right_mem_Icc.mpr hv.1.le)
      rw [hend₁]
      exact h
    have hright : HasDerivWithinAt G (F u) (Ici u) u := by
      have hY := hder₂ u ⟨hu.1.le, hus'⟩
      have hev' : G =ᶠ[𝓝[Ici u] u] Y := by
        filter_upwards [Ico_mem_nhdsGE hus'] with v hv
        exact hGY v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2.le⟩
      have hGu : G u = Y u := hGY u ⟨hu.1, hus'.le⟩
      have hF : F u = f (w.1, q₀.2.1 + u, Y u) := by
        change f (w.1, q₀.2.1 + u, G u) = _
        rw [hGu]
      rw [hF]
      exact hY.congr_of_eventuallyEq hev' hGu
    have hGu : HasDerivAt G (deriv G u) u :=
      (hGan u ⟨by linarith [hu.1, hρ], hu.2⟩).differentiableAt.hasDerivAt
    exact (uniqueDiffWithinAt_Ici u).eq_deriv _ hGu.hasDerivWithinAt hright
  have hmid : ρ / 2 ∈ Ioo (-ρ) ρ := ⟨by linarith, by linarith⟩
  have hH : EqOn (deriv G - F) 0 (Ioo (-ρ) ρ) := by
    apply AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hGan.deriv.sub hFan)
      isPreconnected_Ioo hmid
    filter_upwards [isOpen_Ioo.mem_nhds (show ρ / 2 ∈ Ioo 0 ρ from ⟨by linarith, by linarith⟩)]
      with u hu
    simp [hposDeriv u hu]
  have hds : deriv G s = F s := sub_eq_zero.mp (hH hs)
  have hdiff : HasDerivAt G (deriv G s) s := (hGan s hs).differentiableAt.hasDerivAt
  rw [hds] at hdiff
  exact hdiff
end LocalFlow

section Dependence

universe uP uX

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A local analytic flow with variable initial time: `Ψ (((p, τ), x), s)` is the state at time
`τ + s` of the solution with parameter `p` passing through `x` at time `τ`. -/
private def IsTimeChart (D : Set (P × ℝ × X)) (f : P × ℝ × X → X) (ρ : ℝ) (w₀ : (P × ℝ) × X)
    (Ψ : ((P × ℝ) × X) × ℝ → X) : Prop :=
  0 < ρ ∧ AnalyticOnNhd ℝ Ψ (ball w₀ ρ ×ˢ Ioo (-ρ) ρ) ∧
    (∀ w ∈ ball w₀ ρ, Ψ (w, 0) = w.2) ∧
    ∀ w ∈ ball w₀ ρ, ∀ s ∈ Ioo (-ρ) ρ,
      (w.1.1, w.1.2 + s, Ψ (w, s)) ∈ D ∧
      HasDerivAt (fun u => Ψ (w, u)) (f (w.1.1, w.1.2 + s, Ψ (w, s))) s

/-- Every point of the domain is the centre of a local analytic flow with variable initial
time. -/
private theorem exists_timeChart {D : Set (P × ℝ × X)} {f : P × ℝ × X → X}
    (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D) {q : P × ℝ × X} (hq : q ∈ D) :
    ∃ ρ : ℝ, ∃ Ψ : ((P × ℝ) × X) × ℝ → X, IsTimeChart D f ρ ((q.1, q.2.1), q.2.2) Ψ := by
  let m : (P × ℝ) × ℝ × X → P × ℝ × X := fun r => (r.1.1, r.1.2 + r.2.1, r.2.2)
  have hm : Continuous m := by fun_prop
  have hma : ∀ r, AnalyticAt ℝ m r := fun r =>
    (analyticAt_fst.comp analyticAt_fst).prod
      (((analyticAt_snd.comp analyticAt_fst).add (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_snd.comp analyticAt_snd))
  have hS : IsOpen (m ⁻¹' D) := hD.preimage hm
  have hfm : AnalyticOnNhd ℝ (f ∘ m) (m ⁻¹' D) := fun r hr => (hf _ hr).comp (hma r)
  have hq' : (((q.1, q.2.1), (0 : ℝ), q.2.2) : (P × ℝ) × ℝ × X) ∈ m ⁻¹' D := by
    simpa [m] using hq
  obtain ⟨ρ, hρ, Ψ, hΨa, hΨ0, hΨode⟩ := exists_local_analytic_flow hS hfm hq'
  refine ⟨ρ, Ψ, hρ, hΨa, hΨ0, ?_⟩
  intro w hw s hs
  obtain ⟨hmem, hder⟩ := hΨode w hw s hs
  simp only [m, Function.comp_def, zero_add] at hmem hder
  exact ⟨hmem, hder⟩

/-- Analytic solution family on the time interval `(-η, T + η)` agreeing with the reference
trajectory on `[0, T]`. -/
private def FlowClaim (D : Set (P × ℝ × X)) (f : P × ℝ × X → X) (p₀ : P) (z : ℝ → X) (T : ℝ) :
    Prop :=
  ∃ (U : Set (P × X)) (η : ℝ) (Φ : (P × X) × ℝ → X),
    IsOpen U ∧ (p₀, z 0) ∈ U ∧ 0 < η ∧
    AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-η) (T + η)) ∧
    (∀ w ∈ U, Φ (w, 0) = w.2) ∧
    (∀ w ∈ U, ∀ t ∈ Ioo (-η) (T + η),
      (w.1, t, Φ (w, t)) ∈ D ∧ HasDerivAt (fun s => Φ (w, s)) (f (w.1, t, Φ (w, t))) t) ∧
    ∀ t ∈ Icc 0 T, Φ ((p₀, z 0), t) = z t

/-- A local flow centred at the initial point starts the solution family. -/
private theorem flowClaim_zero {D : Set (P × ℝ × X)} {f : P × ℝ × X → X} {p₀ : P} {z : ℝ → X}
    {ρ : ℝ} {Ψ : ((P × ℝ) × X) × ℝ → X} (hchart : IsTimeChart D f ρ ((p₀, 0), z 0) Ψ) :
    FlowClaim D f p₀ z 0 := by
  obtain ⟨hρ, hΨa, hΨ0, hΨode⟩ := hchart
  let ι : P × X → (P × ℝ) × X := fun w => ((w.1, 0), w.2)
  have hι : Continuous ι := by fun_prop
  have hιa : ∀ w, AnalyticAt ℝ ι w := fun w =>
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  let U : Set (P × X) := ι ⁻¹' ball ((p₀, 0), z 0) ρ
  refine ⟨U, ρ, fun wt => Ψ (ι wt.1, wt.2), isOpen_ball.preimage hι, ?_, hρ, ?_, ?_, ?_, ?_⟩
  · change ι (p₀, z 0) ∈ ball ((p₀, 0), z 0) ρ
    exact mem_ball_self hρ
  · rintro ⟨w, t⟩ ⟨hw, ht⟩
    have ht' : t ∈ Ioo (-ρ) ρ := ⟨ht.1, by simpa using ht.2⟩
    exact (hΨa (ι w, t) ⟨hw, ht'⟩).comp_of_eq
      (((hιa w).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  · intro w hw
    exact hΨ0 (ι w) hw
  · intro w hw t ht
    have ht' : t ∈ Ioo (-ρ) ρ := ⟨ht.1, by simpa using ht.2⟩
    obtain ⟨hmem, hder⟩ := hΨode (ι w) hw t ht'
    simp only [ι, zero_add] at hmem hder
    exact ⟨hmem, hder⟩
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact hΨ0 (ι (p₀, z 0)) (mem_ball_self hρ)

/-- Extension of the solution family by one local analytic flow. -/
private theorem flowClaim_step {D : Set (P × ℝ × X)} {f : P × ℝ × X → X}
    (hf : AnalyticOnNhd ℝ f D) {p₀ : P} {z : ℝ → X}
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (p₀, t, z t)) t)
    {T' T : ℝ} (hT' : 0 ≤ T') (hT'T : T' ≤ T) (hT1 : T ≤ 1)
    (hclaim : FlowClaim D f p₀ z T')
    {ρ : ℝ} {w₀ : (P × ℝ) × X} {Ψ : ((P × ℝ) × X) × ℝ → X}
    (hchart : IsTimeChart D f ρ w₀ Ψ) (hbase : ((p₀, T'), z T') ∈ ball w₀ ρ)
    (hlen : T - T' < ρ) : FlowClaim D f p₀ z T := by
  obtain ⟨U, η, Φ, hU, hU0, hη, hΦa, hΦ0, hΦode, hΦz⟩ := hclaim
  obtain ⟨hρ, hΨa, hΨ0, hΨode⟩ := hchart
  let χ : P × X → (P × ℝ) × X := fun w => ((w.1, T'), Φ (w, T'))
  have hT'mem : T' ∈ Ioo (-η) (T' + η) := ⟨by linarith, by linarith⟩
  have hχa : ∀ w ∈ U, AnalyticAt ℝ χ w := fun w hw =>
    (analyticAt_fst.prod analyticAt_const).prod
      ((hΦa (w, T') ⟨hw, hT'mem⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  let U' : Set (P × X) := U ∩ χ ⁻¹' ball w₀ ρ
  have hU' : IsOpen U' :=
    ContinuousOn.isOpen_inter_preimage (fun w hw => (hχa w hw).continuousAt.continuousWithinAt)
      hU isOpen_ball
  have hχ0 : χ (p₀, z 0) = ((p₀, T'), z T') := by
    change ((p₀, T'), Φ ((p₀, z 0), T')) = ((p₀, T'), z T')
    rw [hΦz T' ⟨hT', le_rfl⟩]
  have hU'0 : (p₀, z 0) ∈ U' := by
    refine ⟨hU0, ?_⟩
    change χ (p₀, z 0) ∈ ball w₀ ρ
    rw [hχ0]
    exact hbase
  let Ψe : (P × X) × ℝ → X := fun wt => Ψ (χ wt.1, wt.2 - T')
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min η ρ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact lt_min hη hρ
  have hmη : m ≤ η := by rw [hmdef]; exact min_le_left _ _
  have hmρ : m ≤ ρ := by rw [hmdef]; exact min_le_right _ _
  have hΨe : ∀ w ∈ U', ∀ t ∈ Ioo (T' - ρ) (T' + ρ),
      (w.1, t, Ψe (w, t)) ∈ D ∧
        HasDerivAt (fun s => Ψe (w, s)) (f (w.1, t, Ψe (w, t))) t := by
    intro w hw t ht
    have hs : t - T' ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hD', hd⟩ := hΨode (χ w) hw.2 (t - T') hs
    have hsum : (χ w).1.2 + (t - T') = t := by
      change T' + (t - T') = t
      ring
    rw [hsum] at hD' hd
    exact ⟨hD', hd.comp_sub_const t T'⟩
  have hseam : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + m), Φ (w, t) = Ψe (w, t) := by
    intro w hw t ht
    refine eqOn_Ioo_of_analytic (analyticOnNhd_slice hf w.1) (a := T' - m) (b := T' + m)
      (t₁ := T') (γ := fun s => Φ (w, s)) (δ := fun s => Ψe (w, s)) ?_ ?_
      ⟨by linarith, by linarith⟩ ?_ ht
    · intro s hs
      exact hΦode w hw.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      exact hΨe w hw s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · change Φ (w, T') = Ψ (χ w, T' - T')
      rw [sub_self, hΨ0 (χ w) hw.2]
  let Φ' : (P × X) × ℝ → X := fun wt => if wt.2 ≤ T' then Φ wt else Ψe wt
  have hR1 : ∀ w ∈ U', ∀ t ∈ Ioo (-η) (T' + m), Φ' (w, t) = Φ (w, t) := by
    intro w hw t ht
    by_cases h : t ≤ T'
    · simp [Φ', h]
    · simp only [Φ', h, if_false]
      exact (hseam w hw t ⟨by linarith, ht.2⟩).symm
  have hR2 : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + ρ), Φ' (w, t) = Ψe (w, t) := by
    intro w hw t ht
    by_cases h : t ≤ T'
    · simp only [Φ', h, if_true]
      exact hseam w hw t ⟨ht.1, by linarith⟩
    · simp [Φ', h]
  have hEv1 : ∀ w ∈ U', ∀ t ∈ Ioo (-η) (T' + m), Φ' =ᶠ[𝓝 (w, t)] Φ := by
    intro w hw t ht
    filter_upwards [(hU'.prod isOpen_Ioo).mem_nhds (show (w, t) ∈ U' ×ˢ Ioo (-η) (T' + m)
      from ⟨hw, ht⟩)] with q hq
    exact hR1 q.1 hq.1 q.2 hq.2
  have hEv2 : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + ρ), Φ' =ᶠ[𝓝 (w, t)] Ψe := by
    intro w hw t ht
    filter_upwards [(hU'.prod isOpen_Ioo).mem_nhds (show (w, t) ∈ U' ×ˢ Ioo (T' - m) (T' + ρ)
      from ⟨hw, ht⟩)] with q hq
    exact hR2 q.1 hq.1 q.2 hq.2
  have hΨea : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + ρ), AnalyticAt ℝ Ψe (w, t) := by
    intro w hw t ht
    have hs : t - T' ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hΨa (χ w, t - T') ⟨hw.2, hs⟩).comp_of_eq
      (((hχa w hw.1).comp_of_eq analyticAt_fst rfl).prod
        (analyticAt_snd.sub analyticAt_const)) rfl
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = min η (T' + ρ - T) := ⟨_, rfl⟩
  have hη' : 0 < η' := by rw [hη'def]; exact lt_min hη (by linarith)
  have hη'η : η' ≤ η := by rw [hη'def]; exact min_le_left _ _
  have hη'ρ : η' ≤ T' + ρ - T := by rw [hη'def]; exact min_le_right _ _
  have hcover : ∀ t ∈ Ioo (-η') (T + η'),
      t ∈ Ioo (-η) (T' + m) ∨ t ∈ Ioo (T' - m) (T' + ρ) := by
    intro t ht
    by_cases h : t < T' + m
    · exact Or.inl ⟨by linarith [ht.1], h⟩
    · exact Or.inr ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨U', η', Φ', hU', hU'0, hη', ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, t⟩ ⟨hw, ht⟩
    rcases hcover t ht with h1 | h2
    · exact (hΦa (w, t) ⟨hw.1, ⟨h1.1, by linarith [h1.2]⟩⟩).congr (hEv1 w hw t h1).symm
    · exact (hΨea w hw t h2).congr (hEv2 w hw t h2).symm
  · intro w hw
    rw [hR1 w hw 0 ⟨by linarith, by linarith⟩]
    exact hΦ0 w hw.1
  · intro w hw t ht
    rcases hcover t ht with h1 | h2
    · have hev : (fun s => Φ' (w, s)) =ᶠ[𝓝 t] (fun s => Φ (w, s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h1] with s hs
        exact hR1 w hw s hs
      obtain ⟨hmem, hder⟩ := hΦode w hw.1 t ⟨h1.1, by linarith [h1.2]⟩
      rw [hR1 w hw t h1]
      exact ⟨hmem, hder.congr_of_eventuallyEq hev⟩
    · have hev : (fun s => Φ' (w, s)) =ᶠ[𝓝 t] (fun s => Ψe (w, s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h2] with s hs
        exact hR2 w hw s hs
      obtain ⟨hmem, hder⟩ := hΨe w hw t ⟨by linarith [h2.1], h2.2⟩
      rw [hR2 w hw t h2]
      exact ⟨hmem, hder.congr_of_eventuallyEq hev⟩
  · intro t ht
    by_cases h : t ≤ T'
    · rw [hR1 (p₀, z 0) hU'0 t ⟨by linarith [ht.1], by linarith⟩]
      exact hΦz t ⟨ht.1, h⟩
    · push_neg at h
      have hTlt : T < T' + ρ := by linarith
      rw [hR2 (p₀, z 0) hU'0 t ⟨by linarith, by linarith [ht.2]⟩]
      have hEq := eqOn_Icc_of_analytic_right (analyticOnNhd_slice hf p₀) (a := T') (b := T)
        (γ := fun s => Ψe ((p₀, z 0), s)) (δ := z)
        (fun s hs => (hΨe (p₀, z 0) hU'0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
          |>.continuousAt.continuousWithinAt)
        (fun s hs => (hΨe (p₀, z 0) hU'0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
        (fun s hs => (hΨe (p₀, z 0) hU'0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
          |>.hasDerivWithinAt)
        (fun s hs => (hz s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          |>.continuousAt.continuousWithinAt)
        (fun s hs => (hz s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivWithinAt)
        (by
          change Ψ (χ (p₀, z 0), T' - T') = z T'
          rw [sub_self, hΨ0 _ hU'0.2, hχ0])
      exact hEq ⟨h.le, ht.2⟩

/-- Analytic dependence of solutions on parameters and initial states along a compact
trajectory of a real-analytic time-dependent field. -/
private theorem exists_analytic_flow_along {D : Set (P × ℝ × X)} {f : P × ℝ × X → X}
    (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D) (p₀ : P) (z : ℝ → X)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (p₀, t, z t)) t) :
    FlowClaim D f p₀ z 1 := by
  have hch : ∀ c : Icc (0 : ℝ) 1, ∃ ρ : ℝ, ∃ Ψ : ((P × ℝ) × X) × ℝ → X, ∃ ρ' : ℝ,
      IsTimeChart D f ρ ((p₀, (c : ℝ)), z c) Ψ ∧ 0 < ρ' ∧ 2 * ρ' ≤ ρ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist t c < ρ' →
        ((p₀, t), z t) ∈ ball ((p₀, (c : ℝ)), z c) ρ := by
    intro c
    obtain ⟨ρ, Ψ, hchart⟩ := exists_timeChart hD hf (hroom c c.2)
    have hρ : 0 < ρ := hchart.1
    have hcw : ContinuousWithinAt (fun t => ((p₀, t), z t)) (Icc 0 1) c :=
      (continuousWithinAt_const.prodMk continuousWithinAt_id).prodMk
        (hz c c.2).continuousAt.continuousWithinAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcw ρ hρ
    refine ⟨ρ, Ψ, min δ (ρ / 2), hchart, lt_min hδ (by linarith), ?_, ?_⟩
    · linarith [min_le_right δ (ρ / 2)]
    · intro t ht hdist
      exact hball ht (lt_of_lt_of_le hdist (min_le_left _ _))
  choose ρ Ψ ρ' hchart hρ' hρρ' hnear using hch
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    (c := fun c : Icc (0 : ℝ) 1 => ball (c : ℝ) (ρ' c)) (fun _ => isOpen_ball)
    (by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hρ' _)⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlam
  have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < lam := by
    simpa [Nat.cast_add, Nat.cast_one] using hn
  have key : ∀ k : ℕ, k ≤ n + 1 →
      FlowClaim D f p₀ z ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div]
      exact flowClaim_zero (hchart ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    | succ k ih =>
      intro hk
      have hc := ih (by omega)
      have hkR : ((k : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
      have hT' : 0 ≤ (k : ℝ) / M := div_nonneg (Nat.cast_nonneg k) hMpos.le
      have hT'1 : (k : ℝ) / M ≤ 1 := (div_le_one hMpos).2 (by linarith)
      have hT1 : ((k + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hMpos).2 (by push_cast; linarith)
      have hdiff : ((k + 1 : ℕ) : ℝ) / M = (k : ℝ) / M + 1 / M := by
        push_cast
        ring
      have hT'T : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by
        rw [hdiff]
        have : 0 ≤ 1 / M := by positivity
        linarith
      obtain ⟨c, hcball⟩ := hleb ((k : ℝ) / M) ⟨hT', hT'1⟩
      have hT'c : (k : ℝ) / M ∈ ball (c : ℝ) (ρ' c) := hcball (mem_ball_self hlam)
      have hTc : ((k + 1 : ℕ) : ℝ) / M ∈ ball (c : ℝ) (ρ' c) := by
        apply hcball
        rw [mem_ball, hdiff, Real.dist_eq]
        have : 0 ≤ 1 / M := by positivity
        rw [show (k : ℝ) / M + 1 / M - (k : ℝ) / M = 1 / M by ring, abs_of_nonneg this]
        exact hstep
      have hlen : ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M < ρ c := by
        rw [mem_ball, Real.dist_eq] at hT'c hTc
        have h1 := (abs_lt.mp hT'c).1
        have h2 := (abs_lt.mp hTc).2
        linarith [hρρ' c]
      exact flowClaim_step hf hroom hz hT' hT'T hT1 hc (hchart c)
        (hnear c _ ⟨hT', hT'1⟩ hT'c) hlen
  have h := key (n + 1) le_rfl
  rwa [div_self hMpos.ne'] at h
end Dependence

/-! ## Analytic dependence of an ODE transfer near a compact trajectory -/

/-- Solutions of a real-analytic parameter-dependent ODE near a known trajectory on `[0, 1]`
exist on `[0, 1]` and depend analytically on parameter, initial state and time. -/
private theorem analytic_ode_dependence (a n : ℕ)
    (D : Set (Space a × ℝ × Space n)) (hD : IsOpen D)
    (f : Space a × ℝ × Space n → Space n) (hf : AnalyticOnNhd ℝ f D)
    (p₀ : Space a) (z : ℝ → Space n)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (p₀, t, z t)) t) :
    ∃ (U : Set (Space a × Space n)) (Φ : (Space a × Space n) × ℝ → Space n),
      IsOpen U ∧ (p₀, z 0) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x) ∧
      (∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
        (p, t, Φ ((p, x), t)) ∈ D ∧
        HasDerivAt (fun s => Φ ((p, x), s)) (f (p, t, Φ ((p, x), t))) t) := by
  obtain ⟨U, η, Φ, hU, hU0, hη, hΦa, hΦ0, hΦode, -⟩ :=
    exists_analytic_flow_along hD hf p₀ z hroom hz
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-η) (1 + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨U, Φ, hU, hU0, hΦa.mono (prod_mono le_rfl hsub), ?_, ?_⟩
  · intro p x hpx
    exact hΦ0 (p, x) hpx
  · intro p x hpx t ht
    exact hΦode (p, x) hpx t (hsub ht)

end LocalAnalyticFlows

end AnalyticFlowChain

namespace AddBRoom

variable {S : AdditiveBSpec}

private theorem layout_eq_blocks (x : Space (bDim S)) :
    additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension x =
      (layClock S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layOuter S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layAction S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        laySlow S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layLeft S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layRight S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layState S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layParam S.slow.count S.left.count S.right.count S.ordinaryDimension x) := by
  apply Prod.ext
  · exact additiveLayout_clock _ _ _ _ x
  apply Prod.ext
  · exact additiveLayout_outer _ _ _ _ x
  apply Prod.ext
  · exact additiveLayout_action _ _ _ _ x
  apply Prod.ext
  · exact additiveLayout_slow _ _ _ _ x
  apply Prod.ext
  · exact additiveLayout_left _ _ _ _ x
  apply Prod.ext
  · exact additiveLayout_right _ _ _ _ x
  apply Prod.ext
  · exact additiveLayout_state _ _ _ _ x
  · exact additiveLayout_param _ _ _ _ x

private theorem withStateB_blocks (x : Space (bDim S)) (y : ℝ) :
    addBInner S (withStateB S x y) = addBInner S x ∧
      addBOuter S (withStateB S x y) = addBOuter S x ∧
      addBDelta S (withStateB S x y) = addBDelta S x ∧
      addBChi S (withStateB S x y) = addBChi S x ∧
      addBLeftAmp S (withStateB S x y) = addBLeftAmp S x ∧
      addBRightAmp S (withStateB S x y) = addBRightAmp S x ∧
      addBState S (withStateB S x y) = y ∧
      addBParam S (withStateB S x y) = addBParam S x := by
  let s := S.slow.count
  let e := S.left.count
  let h := S.right.count
  let o := S.ordinaryDimension
  let tup :=
    (layClock s e h o x, layOuter s e h o x, layAction s e h o x, laySlow s e h o x,
      layLeft s e h o x, layRight s e h o x, y, layParam s e h o x)
  have happ : (additiveLayout s e h o) (withStateB S x y) = tup := by
    simpa only [withStateB, tup] using (additiveLayout s e h o).apply_symm_apply tup
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [addBInner]
    rw [← additiveLayout_clock s e h o (withStateB S x y), happ]
  · simp only [addBOuter]
    rw [← additiveLayout_outer s e h o (withStateB S x y), happ]
  · simp only [addBDelta]
    rw [← additiveLayout_action s e h o (withStateB S x y), happ]
  · simp only [addBChi]
    rw [← additiveLayout_slow s e h o (withStateB S x y), happ]
  · simp only [addBLeftAmp]
    rw [← additiveLayout_left s e h o (withStateB S x y), happ]
  · simp only [addBRightAmp]
    rw [← additiveLayout_right s e h o (withStateB S x y), happ]
  · simp only [addBState]
    rw [← additiveLayout_state s e h o (withStateB S x y), happ]
  · simp only [addBParam]
    rw [← additiveLayout_param s e h o (withStateB S x y), happ]

private theorem withStateB_self (x : Space (bDim S)) :
    withStateB S x (addBState S x) = x := by
  let s := S.slow.count
  let e := S.left.count
  let h := S.right.count
  let o := S.ordinaryDimension
  simp only [withStateB]
  rw [← layout_eq_blocks (S := S) x]
  exact (additiveLayout s e h o).symm_apply_apply x

private theorem withStateB_formula (x : Space (bDim S)) (y t z : ℝ) :
    addBFormula S (withStateB S x y) t z = addBFormula S x t z := by
  obtain ⟨hi, ho, hδ, hχ, he, hd, _hs, hp⟩ := withStateB_blocks (S := S) x y
  rw [addBFormula_eq, addBFormula_eq]
  have hEnd : addBEnd S (withStateB S x y) = addBEnd S x := by
    simp only [addBEnd, certOuterEndpoint, hi, ho, hδ]
  have hArg : addBArg S (withStateB S x y) t z = addBArg S x t z := by
    simp only [addBArg, addBSlow, addBLeft, addBRight, addBW, hi, ho, hδ, hχ, he, hd, hp, hEnd]
  rw [hEnd, hi, hArg]

private theorem withStateB_continuous (x : Space (bDim S)) :
    Continuous (fun y => withStateB S x y) := by
  let s := S.slow.count
  let e := S.left.count
  let h := S.right.count
  let o := S.ordinaryDimension
  suffices Continuous (fun y => (additiveLayout s e h o).symm
      (layClock s e h o x, layOuter s e h o x, layAction s e h o x, laySlow s e h o x,
        layLeft s e h o x, layRight s e h o x, y, layParam s e h o x)) by
    simpa [withStateB] using this
  refine (additiveLayout s e h o).symm.continuous.comp ?_
  exact continuous_const.prodMk <| continuous_const.prodMk <| continuous_const.prodMk <|
    continuous_const.prodMk <| continuous_const.prodMk <| continuous_const.prodMk <|
      continuous_id.prodMk continuous_const

private theorem ampFacts (M : AddBRoom S) :
    M.amp ≤ (1 : ℝ) / 64 ∧
      M.amp ≤ (1 : ℝ) / 4 ∧
      M.amp < S.profileRadius ∧
      M.amp < (1 : ℝ) / 4 ∧
      (0 : ℝ) < M.thr ∧
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
        S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|)) ∧
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
        S.stateRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|)) := by
  let D := additiveBRoomData S
  have hM : 0 ≤ addBPowerMass D := addBPowerMass_nonneg D
  have hexp : 1 ≤ Real.exp (addBPowerMass D) := Real.one_le_exp hM
  have hfactor : 1 ≤ Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) := by
    have hratio : 1 ≤ 1 + |D.boundRatio| := by linarith [abs_nonneg D.boundRatio]
    calc
      1 = 1 * 1 := by ring
      _ ≤ Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) :=
        mul_le_mul hexp hratio (by positivity) (by positivity)
  have hbudget : addBBudget D ≤ 1 / 64 := by
    unfold addBBudget
    rw [div_le_iff₀ (by positivity)]
    have hden : 64 ≤ 64 * Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) := by
      nlinarith [hfactor]
    nlinarith
  have hZ : 0 ≤ min (min (1 : ℝ) S.profileRadius) S.stateRadius := by
    have h1 : 0 ≤ min (1 : ℝ) S.profileRadius :=
      le_min zero_le_one S.profileRadius_positive.le
    exact le_min h1 S.stateRadius_positive.le
  have hmin1 : min (min (1 : ℝ) S.profileRadius) S.stateRadius ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hminP : min (min (1 : ℝ) S.profileRadius) S.stateRadius ≤ S.profileRadius :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hminS : min (min (1 : ℝ) S.profileRadius) S.stateRadius ≤ S.stateRadius :=
    min_le_right _ _
  have hamp64 : M.amp ≤ 1 / 64 := by
    calc
      M.amp ≤ addBBudget D * min (min 1 S.profileRadius) S.stateRadius := M.amp_le
      _ ≤ addBBudget D * 1 := mul_le_mul_of_nonneg_left hmin1 (addBBudget_pos D).le
      _ = addBBudget D := by ring
      _ ≤ 1 / 64 := hbudget
  have hquart : M.amp ≤ 1 / 4 := hamp64.trans (by norm_num)
  have hquartLt : M.amp < 1 / 4 := lt_of_le_of_lt hamp64 (by norm_num)
  have hthr : (0 : ℝ) < M.thr :=
    lt_trans (by norm_num : (0 : ℝ) < 1)
      (lt_of_le_of_lt (le_max_left (1 : ℝ) (addBThr D)) M.thr_large)
  have hbudexp : Real.exp (addBPowerMass D) * addBBudget D =
      1 / (64 * (1 + |D.boundRatio|)) := by
    unfold addBBudget
    field_simp
  have hexpP : Real.exp (addBPowerMass D) * M.amp ≤
      S.profileRadius / (64 * (1 + |D.boundRatio|)) := by
    calc
      Real.exp (addBPowerMass D) * M.amp ≤
          Real.exp (addBPowerMass D) *
            (addBBudget D * min (min 1 S.profileRadius) S.stateRadius) :=
        mul_le_mul_of_nonneg_left M.amp_le (Real.exp_pos _).le
      _ = (Real.exp (addBPowerMass D) * addBBudget D) *
            min (min 1 S.profileRadius) S.stateRadius := by ring
      _ = (1 / (64 * (1 + |D.boundRatio|))) *
            min (min 1 S.profileRadius) S.stateRadius := by rw [hbudexp]
      _ ≤ (1 / (64 * (1 + |D.boundRatio|))) * S.profileRadius :=
        mul_le_mul_of_nonneg_left hminP (by positivity)
      _ = S.profileRadius / (64 * (1 + |D.boundRatio|)) := by ring
  have hexpS : Real.exp (addBPowerMass D) * M.amp ≤
      S.stateRadius / (64 * (1 + |D.boundRatio|)) := by
    calc
      Real.exp (addBPowerMass D) * M.amp ≤
          Real.exp (addBPowerMass D) *
            (addBBudget D * min (min 1 S.profileRadius) S.stateRadius) :=
        mul_le_mul_of_nonneg_left M.amp_le (Real.exp_pos _).le
      _ = (Real.exp (addBPowerMass D) * addBBudget D) *
            min (min 1 S.profileRadius) S.stateRadius := by ring
      _ = (1 / (64 * (1 + |D.boundRatio|))) *
            min (min 1 S.profileRadius) S.stateRadius := by rw [hbudexp]
      _ ≤ (1 / (64 * (1 + |D.boundRatio|))) * S.stateRadius :=
        mul_le_mul_of_nonneg_left hminS (by positivity)
      _ = S.stateRadius / (64 * (1 + |D.boundRatio|)) := by ring
  have hplt : M.amp < S.profileRadius := by
    calc
      M.amp ≤ addBBudget D * min (min 1 S.profileRadius) S.stateRadius := M.amp_le
      _ ≤ (1 / 64) * min (min 1 S.profileRadius) S.stateRadius :=
        mul_le_mul_of_nonneg_right hbudget hZ
      _ ≤ (1 / 64) * S.profileRadius := mul_le_mul_of_nonneg_left hminP (by norm_num)
      _ < 1 * S.profileRadius :=
        mul_lt_mul_of_pos_right (by norm_num) S.profileRadius_positive
      _ = S.profileRadius := by ring
  exact ⟨hamp64, hquart, hplt, hquartLt, hthr, hexpP, hexpS⟩

private theorem mem_box (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain) :
    M.thr < addBInner S x ∧
      4 * addBInner S x < addBOuter S x ∧
      |addBDelta S x| < M.amp ∧
      ‖addBChi S x‖ < M.amp ∧
      ‖addBLeftAmp S x‖ < M.amp ∧
      ‖addBRightAmp S x‖ < M.amp ∧
      |addBState S x - S.stateCenter| < M.inRad ∧
      ‖addBParam S x - S.parameterCenter‖ < M.pSlack := by
  unfold domain admitBox at hx
  simp only [mem_inter_iff, mem_setOf, addBInner, addBOuter, addBDelta, addBChi, addBLeftAmp,
    addBRightAmp, addBState, addBParam] at hx
  exact hx

private theorem fast_value_le (X : Space S.slow.count) (E : Space S.left.count)
    (H : Space S.right.count) (z : ℝ) (η : Space S.ordinaryDimension)
    (hX : ‖X‖ < S.profileRadius) (hE : ‖E‖ < S.profileRadius / 2)
    (hH : ‖H‖ < S.profileRadius / 2) (hz : |z - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η)| ≤
      (2 * S.field.bound / S.profileRadius) * (‖E‖ ⊔ ‖H‖) := by
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  set s : ℝ := ‖E‖ ⊔ ‖H‖ with hs
  have hsnn : 0 ≤ s := le_trans (norm_nonneg _) (le_max_left _ _)
  have hs2 : s < S.profileRadius / 2 := max_lt hE hH
  have hzC : ‖((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hηC : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact hη
  have hXc : ‖complexify X‖ < S.profileRadius := by rw [norm_complexify]; exact hX
  set ARGS : ℂ → ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 +
      S.ordinaryDimension) :=
    fun lam => Fin.append (Fin.append (Fin.append (Fin.append (complexify X) (lam • complexify E))
      (lam • complexify H)) (fun _ : Fin 1 => ((z : ℝ) : ℂ))) (complexify η) with hARGS
  set ψ : ℂ → ℂ := fun lam => S.field.value (ARGS lam) with hψ
  have hψ0 : ψ 0 = 0 := by
    have hzero := S.zero_fast (complexify X) ((z : ℝ) : ℂ) (complexify η) hXc hzC hηC
    simpa [hψ, hARGS, zero_smul] using hzero
  have hARGS1 : ARGS 1 = complexify (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) := by
    simp only [hARGS, one_smul, complexify_append]
    rfl
  have hval1 : S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) = (ψ 1).re := by
    simp only [hψ]
    rw [hARGS1]
    rfl
  rw [hval1]
  have hre : |(ψ 1).re| ≤ ‖ψ 1‖ := Complex.abs_re_le_norm _
  by_cases hs0 : s = 0
  · have hE0 : E = 0 :=
      norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_left _ _) (norm_nonneg _))
    have hH0 : H = 0 :=
      norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_right _ _) (norm_nonneg _))
    have hc0 : ∀ n, complexify (0 : Space n) = 0 := fun n => by
      funext
      simp [complexify]
    have h1 : ψ 1 = ψ 0 := by
      simp only [hψ, hARGS, hE0, hH0, hc0, smul_zero]
    rw [h1, hψ0, hs0]
    simp
  · have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hs0)
    set R : ℝ := S.profileRadius / (2 * s) with hR
    have h2s : (0 : ℝ) < 2 * s := by linarith
    have hR1 : 1 < R := by
      rw [hR, lt_div_iff₀ h2s]
      linarith
    have hRs : R * s = S.profileRadius / 2 := by
      rw [hR]
      field_simp
    have hroom : ∀ lam ∈ ball (0 : ℂ) R, ARGS lam ∈ S.field.domain := by
      intro lam hlam
      rw [mem_ball, dist_zero_right] at hlam
      have hls : ‖lam‖ * s < S.profileRadius / 2 := by
        have := mul_lt_mul_of_pos_right hlam hspos
        rwa [hRs] at this
      refine S.larger_room _ _ _ _ _ hXc ?_ ?_ hzC hηC
      · rw [norm_smul, norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_left ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
      · rw [norm_smul, norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_right ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
    have hARGSan : ∀ lam : ℂ, AnalyticAt ℂ ARGS lam := by
      intro lam
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
          · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [hARGS, Fin.append_left]
              exact analyticAt_const
            · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
              exact analyticAt_id.mul analyticAt_const
          · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
            exact analyticAt_id.mul analyticAt_const
        · simp only [hARGS, Fin.append_left, Fin.append_right]
          exact analyticAt_const
      · simp only [hARGS, Fin.append_right]
        exact analyticAt_const
    have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R) := fun lam hlam =>
      ((S.field.analytic _ (hroom lam hlam)).comp
        (hARGSan lam)).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo ψ (ball (0 : ℂ) R) (closedBall (ψ 0) S.field.bound) := by
      intro lam hlam
      rw [mem_closedBall, hψ0, dist_zero_right]
      exact S.field.bounded _ (hroom lam hlam)
    have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, norm_one]
      exact hR1
    have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
    have hReq : S.field.bound / R = (2 * S.field.bound / S.profileRadius) * s := by
      rw [hR]
      field_simp
    exact hre.trans (hReq ▸ hSch)

private theorem realValue_state_lip (X : Space S.slow.count) (E : Space S.left.count)
    (H : Space S.right.count) (η : Space S.ordinaryDimension)
    (hX : ‖X‖ < S.profileRadius) (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (R' : ℝ) (hR' : R' < S.stateRadius)
    (z₁ z₂ : ℝ) (h₁ : |z₁ - S.stateCenter| ≤ R') (h₂ : |z₂ - S.stateCenter| ≤ R') :
    |S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z₁)) η) -
      S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z₂)) η)| ≤
      (2 * S.field.bound / (S.stateRadius - R')) * |z₁ - z₂| := by
  set δ : ℝ := S.stateRadius - R' with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    linarith
  have hB : 0 ≤ S.field.bound := S.field.bound_positive.le
  set ψ : ℂ → ℂ := fun w => S.field.value (Fin.append (Fin.append (Fin.append (Fin.append
    (complexify X) (complexify E)) (complexify H)) (fun _ : Fin 1 => w)) (complexify η)) with hψ
  have hXc : ‖complexify X‖ < S.profileRadius := by rw [norm_complexify]; exact hX
  have hEc : ‖complexify E‖ < S.profileRadius := by rw [norm_complexify]; exact hE
  have hHc : ‖complexify H‖ < S.profileRadius := by rw [norm_complexify]; exact hH
  have hηc : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact hη
  have hroom : ∀ w ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius,
      Fin.append (Fin.append (Fin.append (Fin.append (complexify X) (complexify E))
        (complexify H)) (fun _ : Fin 1 => w)) (complexify η) ∈ S.field.domain := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    exact S.larger_room _ _ _ _ _ hXc hEc hHc hw hηc
  have hARGS : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => Fin.append (Fin.append (Fin.append
      (Fin.append (complexify X) (complexify E)) (complexify H)) (fun _ : Fin 1 => w))
      (complexify η)) w := by
    intro w
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_left, Fin.append_right]
        exact analyticAt_id
    · simp only [Fin.append_right]
      exact analyticAt_const
  have hbounded : ∀ w ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius, ‖ψ w‖ ≤ S.field.bound :=
    fun w hw => S.field.bounded _ (hroom w hw)
  have hsub : ball ((z₁ : ℝ) : ℂ) δ ⊆ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have hc : dist ((z₁ : ℝ) : ℂ) ((S.stateCenter : ℝ) : ℂ) ≤ R' := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h₁
    calc
      dist w ((S.stateCenter : ℝ) : ℂ) ≤
          dist w ((z₁ : ℝ) : ℂ) + dist ((z₁ : ℝ) : ℂ) ((S.stateCenter : ℝ) : ℂ) :=
        dist_triangle _ _ _
      _ < δ + R' := add_lt_add_of_lt_of_le hw hc
      _ = S.stateRadius := by rw [hδ]; ring
  have hz₁mem := hsub (mem_ball_self hδpos)
  have hz₂mem : ((z₂ : ℝ) : ℂ) ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hreal : ∀ z : ℝ, S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) = (ψ (z : ℂ)).re := by
    intro z
    show (S.field.value (complexify _)).re = _
    rw [complexify_append, complexify_append, complexify_append, complexify_append]
    rfl
  rw [hreal z₁, hreal z₂, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hdist : ‖ψ ((z₁ : ℝ) : ℂ) - ψ ((z₂ : ℝ) : ℂ)‖ =
      dist (ψ ((z₂ : ℝ) : ℂ)) (ψ ((z₁ : ℝ) : ℂ)) := by
    rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hzdist : dist ((z₂ : ℝ) : ℂ) ((z₁ : ℝ) : ℂ) = |z₁ - z₂| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hdist]
  by_cases hnear : |z₁ - z₂| < δ
  · have hdiff : DifferentiableOn ℂ ψ (ball ((z₁ : ℝ) : ℂ) δ) := fun w hw =>
      (AnalyticAt.comp (g := S.field.value)
        (f := fun w : ℂ => Fin.append (Fin.append (Fin.append (Fin.append (complexify X)
          (complexify E)) (complexify H)) (fun _ : Fin 1 => w)) (complexify η))
        (S.field.analytic _ (hroom w (hsub hw))) (hARGS w)).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo ψ (ball ((z₁ : ℝ) : ℂ) δ)
        (closedBall (ψ ((z₁ : ℝ) : ℂ)) (2 * S.field.bound)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖ψ w - ψ ((z₁ : ℝ) : ℂ)‖ ≤ ‖ψ w‖ + ‖ψ ((z₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ S.field.bound + S.field.bound :=
          add_le_add (hbounded w (hsub hw)) (hbounded _ hz₁mem)
        _ = 2 * S.field.bound := by ring
    have hz₂ball : ((z₂ : ℝ) : ℂ) ∈ ball ((z₁ : ℝ) : ℂ) δ := by
      rw [mem_ball, hzdist]
      exact hnear
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps hz₂ball
    rw [hzdist] at h
    have hfac : (2 * S.field.bound) / δ = 2 * S.field.bound / (S.stateRadius - R') := by
      rw [hδ]
    exact hfac ▸ h
  · rw [not_lt] at hnear
    have h2B : dist (ψ ((z₂ : ℝ) : ℂ)) (ψ ((z₁ : ℝ) : ℂ)) ≤ 2 * S.field.bound := by
      rw [dist_eq_norm]
      calc
        ‖ψ ((z₂ : ℝ) : ℂ) - ψ ((z₁ : ℝ) : ℂ)‖ ≤
            ‖ψ ((z₂ : ℝ) : ℂ)‖ + ‖ψ ((z₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ S.field.bound + S.field.bound :=
          add_le_add (hbounded _ hz₂mem) (hbounded _ hz₁mem)
        _ = 2 * S.field.bound := by ring
    refine h2B.trans ?_
    have h1 : 1 ≤ |z₁ - z₂| / δ := by
      rw [le_div_iff₀ hδpos]
      linarith
    calc
      2 * S.field.bound = 2 * S.field.bound * 1 := by ring
      _ ≤ 2 * S.field.bound * (|z₁ - z₂| / δ) :=
        mul_le_mul_of_nonneg_left h1 (by linarith [hB])
      _ = 2 * S.field.bound / δ * |z₁ - z₂| := by ring
      _ = 2 * S.field.bound / (S.stateRadius - R') * |z₁ - z₂| := by rw [hδ]

private theorem profile_strict (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖addBSlow S x t‖ < S.profileRadius ∧
      ‖addBLeft S x t‖ < S.profileRadius / 2 ∧
      ‖addBRight S x t‖ < S.profileRadius / 2 ∧
      0 < addBW S x t := by
  obtain ⟨hamp64, -, hampP, -, -, hexpP, -⟩ := M.ampFacts
  obtain ⟨hq, -, -, hχ, he, hd, -, -⟩ := M.mem_box hx
  obtain ⟨hwq, -, hslow, hleft, hright⟩ := M.profile_bounds hx ht
  have hmass : 0 ≤ addBPowerMass (additiveBRoomData S) := addBPowerMass_nonneg _
  have hone : (1 : ℝ) ≤ Real.exp (addBPowerMass (additiveBRoomData S)) := Real.one_le_exp hmass
  have hexpAmp : Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
      S.profileRadius / 64 := by
    calc
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
          S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|)) := hexpP
      _ ≤ S.profileRadius / 64 := by
        have hden : (64 : ℝ) ≤ 64 * (1 + |(additiveBRoomData S).boundRatio|) := by
          have : (1 : ℝ) ≤ 1 + |(additiveBRoomData S).boundRatio| := by
            linarith [abs_nonneg (additiveBRoomData S).boundRatio]
          nlinarith
        exact div_le_div_of_nonneg_left S.profileRadius_positive.le (by norm_num) hden
  have hslowLt : ‖addBSlow S x t‖ < S.profileRadius := by
    have hχlt : Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBChi S x‖ <
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
      mul_lt_mul_of_pos_left hχ (Real.exp_pos _)
    exact lt_of_le_of_lt hslow (lt_of_lt_of_le hχlt (hexpAmp.trans
      (by nlinarith [S.profileRadius_positive] : S.profileRadius / 64 ≤ S.profileRadius)))
  have hleftLt : ‖addBLeft S x t‖ < S.profileRadius / 2 := by
    have hexple : Real.exp (-(addBW S x t - addBInner S x) / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have : -(addBW S x t - addBInner S x) / 4 ≤ 0 := by nlinarith [hwq]
        exact this)
    have hle : ‖addBLeft S x t‖ ≤ ‖addBLeftAmp S x‖ := by
      calc
        ‖addBLeft S x t‖ ≤ ‖addBLeftAmp S x‖ *
            Real.exp (-(addBW S x t - addBInner S x) / 4) := hleft
        _ ≤ ‖addBLeftAmp S x‖ * 1 :=
          mul_le_mul_of_nonneg_left hexple (norm_nonneg _)
        _ = ‖addBLeftAmp S x‖ := by ring
    have hampHalf : M.amp ≤ S.profileRadius / 64 := by
      calc
        M.amp = 1 * M.amp := by ring
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
          mul_le_mul_of_nonneg_right hone M.amp_pos.le
        _ ≤ S.profileRadius / 64 := hexpAmp
    exact lt_of_le_of_lt hle (lt_trans he (lt_of_le_of_lt hampHalf
      (by nlinarith [S.profileRadius_positive])))
  have hrightLt : ‖addBRight S x t‖ < S.profileRadius / 2 := by
    have hexple : Real.exp (-(addBEnd S x - addBW S x t) / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      have hwp : addBW S x t ≤ addBEnd S x := (M.profile_bounds hx ht).2.1
      exact Real.exp_le_exp.mpr (by
        have : -(addBEnd S x - addBW S x t) / 4 ≤ 0 := by nlinarith [hwp]
        exact this)
    have hle : ‖addBRight S x t‖ ≤
        Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ := by
      calc
        ‖addBRight S x t‖ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) *
            ‖addBRightAmp S x‖ * Real.exp (-(addBEnd S x - addBW S x t) / 4) := hright
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ * 1 :=
          mul_le_mul_of_nonneg_left hexple (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        _ = Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ := by ring
    have hlt : Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ <
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
      mul_lt_mul_of_pos_left hd (Real.exp_pos _)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt (hexpAmp.trans (by
      nlinarith [S.profileRadius_positive])))
  have hwpos : 0 < addBW S x t := by
    have hqpos : 0 < addBInner S x := by
      linarith [(M.end_bounds hx).2.1]
    exact lt_of_lt_of_le hqpos hwq
  exact ⟨hslowLt, hleftLt, hrightLt, hwpos⟩

private theorem arg_mem (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain)
    {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z - S.stateCenter| < S.stateRadius) :
    complexify (addBArg S x t z) ∈ S.field.domain := by
  obtain ⟨hslow, hleft, hright, -⟩ := M.profile_strict hx ht
  obtain ⟨-, -, -, -, -, -, -, hη⟩ := M.mem_box hx
  have hXc : ‖complexify (addBSlow S x t)‖ < S.profileRadius := by
    rw [norm_complexify]; exact hslow
  have hEc : ‖complexify (addBLeft S x t)‖ < S.profileRadius := by
    rw [norm_complexify]
    linarith [S.profileRadius_positive]
  have hHc : ‖complexify (addBRight S x t)‖ < S.profileRadius := by
    rw [norm_complexify]
    linarith [S.profileRadius_positive]
  have hzC : ‖((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hηC : ‖complexify (addBParam S x) - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify (addBParam S x) - complexify S.parameterCenter =
        complexify (addBParam S x - S.parameterCenter) := by
      funext j
      simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact lt_trans hη M.pSlack_small
  have hzfun : complexify (fun _ : Fin 1 => z) = fun _ => ((z : ℝ) : ℂ) := by
    funext _
    simp [complexify]
  have harg : complexify (addBArg S x t z) =
      Fin.append (Fin.append (Fin.append (Fin.append (complexify (addBSlow S x t))
        (complexify (addBLeft S x t))) (complexify (addBRight S x t)))
        (complexify (fun _ : Fin 1 => z))) (complexify (addBParam S x)) := by
    simp only [addBArg, complexify_append]
  rw [harg, hzfun]
  exact S.larger_room _ _ _ _ _ hXc hEc hHc hzC hηC

private theorem state_mem (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain)
    {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z - S.stateCenter| < S.stateRadius) :
    (x, t, z) ∈ M.stateDomain := by
  refine ⟨hx, (M.profile_strict hx ht).2.2.2, M.arg_mem hx ht hz, hz⟩

private theorem clock_analytic {u : Space (bDim S) × ℝ × ℝ} :
    AnalyticAt ℝ (fun v => addBInner S v.1) u :=
  (layClock_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst

private theorem outer_analytic {u : Space (bDim S) × ℝ × ℝ} :
    AnalyticAt ℝ (fun v => addBOuter S v.1) u :=
  (layOuter_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst

private theorem delta_analytic {u : Space (bDim S) × ℝ × ℝ} :
    AnalyticAt ℝ (fun v => addBDelta S v.1) u :=
  (layAction_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst

private theorem end_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) : AnalyticAt ℝ (fun v => addBEnd S v.1) u := by
  obtain ⟨-, hquart, -, -, hthr, -, -⟩ := M.ampFacts
  have hxA : u.1 ∈ admitBox S.slow.count S.left.count S.right.count S.ordinaryDimension
      M.thr M.amp M.inRad M.pSlack S.stateCenter S.parameterCenter := by
    simpa [domain] using hx
  exact (certOuterEndpoint_analytic S.slow.count S.left.count S.right.count S.ordinaryDimension
    M.thr M.amp hthr hquart M.inRad M.pSlack S.stateCenter S.parameterCenter u.1 hxA).comp
      analyticAt_fst

private theorem time_analytic {u : Space (bDim S) × ℝ × ℝ} :
    AnalyticAt ℝ (fun v => v.2.1) u :=
  analyticAt_fst.comp analyticAt_snd

private theorem addBW_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) : AnalyticAt ℝ (fun v => addBW S v.1 v.2.1) u := by
  have hq := clock_analytic (S := S) (u := u)
  have hp := M.end_analytic hx
  have ht := time_analytic (S := S) (u := u)
  have hsub := analyticAt_of_forall_eq (hp.sub hq) (fun _ => rfl)
  have hmul := analyticAt_of_forall_eq (ht.mul hsub) (fun _ => rfl)
  exact analyticAt_of_forall_eq (hq.add hmul) (fun v => by
    simp [addBW, addBInner, addBEnd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply])

private theorem action_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) (hw : 0 < addBW S u.1 u.2.1) :
    AnalyticAt ℝ (fun v => action (addBInner S v.1) (addBDelta S v.1) (addBW S v.1 v.2.1)) u := by
  have hqpos : 0 < addBInner S u.1 := by linarith [(M.end_bounds hx).2.1]
  have hq := clock_analytic (S := S) (u := u)
  have hw_an := M.addBW_analytic hx
  have hδ := delta_analytic (S := S) (u := u)
  have hdiv : AnalyticAt ℝ (fun v => addBW S v.1 v.2.1 / addBInner S v.1) u :=
    analyticAt_of_forall_eq (hw_an.div hq hqpos.ne') (fun _ => rfl)
  have hlog : AnalyticAt ℝ (fun v => Real.log (addBW S v.1 v.2.1 / addBInner S v.1)) u :=
    analyticAt_comp_apply hdiv (analyticAt_log (div_pos hw hqpos))
  have hδq := analyticAt_of_forall_eq (hδ.mul hq) (fun _ => rfl)
  have hmul := analyticAt_of_forall_eq (hδq.mul hlog) (fun _ => rfl)
  exact analyticAt_of_forall_eq (hw_an.add hmul) (fun v => by
    simp [action, Pi.add_apply, Pi.mul_apply])

private theorem slowCoord_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) (hw : 0 < addBW S u.1 u.2.1) (j : Fin S.slow.count) :
    AnalyticAt ℝ (fun v => addBSlow S v.1 v.2.1 j) u := by
  have hqpos : 0 < addBInner S u.1 := by linarith [(M.end_bounds hx).2.1]
  have hQpos : 0 < addBOuter S u.1 := by
    have hq1 : 1 < addBInner S u.1 := (M.end_bounds hx).2.1
    have h4 := (M.mem_box hx).2.1
    linarith
  have hq := clock_analytic (S := S) (u := u)
  have hQ := outer_analytic (S := S) (u := u)
  have hw_an := M.addBW_analytic hx
  have hχ : AnalyticAt ℝ (fun v => addBChi S v.1 j) u := by
    have hvec : AnalyticAt ℝ (fun v => addBChi S v.1) u :=
      (laySlow_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst
    exact analyticAt_pi_iff.mp hvec j
  by_cases hex : S.slow.exponent j < 0
  · have hquot : AnalyticAt ℝ (fun v => addBW S v.1 v.2.1 / addBInner S v.1) u :=
      analyticAt_of_forall_eq (hw_an.div hq hqpos.ne') (fun _ => rfl)
    have hrpow :=
      AnalyticAt.fun_comp_of_eq
        (f := fun v : Space (bDim S) × ℝ × ℝ => addBW S v.1 v.2.1 / addBInner S v.1)
        (g := fun t : ℝ => Real.rpow t (S.slow.exponent j : ℝ))
        (rpow_analyticAt_of_pos (div_pos hw hqpos) (S.slow.exponent j : ℝ)) hquot rfl
    exact analyticAt_of_forall_eq (hχ.mul hrpow) (fun v => by
      simp only [Pi.mul_apply, addBSlow, slowProfiles, if_pos hex])
  · have hquot : AnalyticAt ℝ (fun v => addBW S v.1 v.2.1 / addBOuter S v.1) u :=
      analyticAt_of_forall_eq (hw_an.div hQ hQpos.ne') (fun _ => rfl)
    have hrpow :=
      AnalyticAt.fun_comp_of_eq
        (f := fun v : Space (bDim S) × ℝ × ℝ => addBW S v.1 v.2.1 / addBOuter S v.1)
        (g := fun t : ℝ => Real.rpow t (S.slow.exponent j : ℝ))
        (rpow_analyticAt_of_pos (div_pos hw hQpos) (S.slow.exponent j : ℝ)) hquot rfl
    exact analyticAt_of_forall_eq (hχ.mul hrpow) (fun v => by
      simp only [Pi.mul_apply, addBSlow, slowProfiles, if_neg hex])

private theorem leftCoord_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) (hw : 0 < addBW S u.1 u.2.1) (j : Fin S.left.count) :
    AnalyticAt ℝ (fun v => addBLeft S v.1 v.2.1 j) u := by
  have hqpos : 0 < addBInner S u.1 := by linarith [(M.end_bounds hx).2.1]
  have hq := clock_analytic (S := S) (u := u)
  have hw_an := M.addBW_analytic hx
  have hact := M.action_analytic hx hw
  have he : AnalyticAt ℝ (fun v => addBLeftAmp S v.1 j) u := by
    have hvec : AnalyticAt ℝ (fun v => addBLeftAmp S v.1) u :=
      (layLeft_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst
    exact analyticAt_pi_iff.mp hvec j
  have hquot : AnalyticAt ℝ (fun v => addBW S v.1 v.2.1 / addBInner S v.1) u :=
    analyticAt_of_forall_eq (hw_an.div hq hqpos.ne') (fun _ => rfl)
  have hrpow :=
    AnalyticAt.fun_comp_of_eq
      (f := fun v : Space (bDim S) × ℝ × ℝ => addBW S v.1 v.2.1 / addBInner S v.1)
      (g := fun t : ℝ => Real.rpow t (S.leftPower j : ℝ))
      (rpow_analyticAt_of_pos (div_pos hw hqpos) (S.leftPower j : ℝ)) hquot rfl
  have hcoef : AnalyticAt ℝ (fun _ : Space (bDim S) × ℝ × ℝ => -(S.left.weight j : ℝ)) u :=
    analyticAt_const
  have hgap := analyticAt_of_forall_eq (hact.sub hq) (fun _ => rfl)
  have hexp : AnalyticAt ℝ (fun v => Real.exp (-(S.left.weight j : ℝ) *
      (action (addBInner S v.1) (addBDelta S v.1) (addBW S v.1 v.2.1) - addBInner S v.1))) u :=
    analyticAt_of_forall_eq ((hcoef.mul hgap).rexp') (fun _ => rfl)
  have hprod := analyticAt_of_forall_eq ((he.mul hrpow).mul hexp) (fun _ => rfl)
  exact analyticAt_of_forall_eq hprod (fun v => by
    simp only [Pi.mul_apply, addBLeft, additiveLeftProfiles])

private theorem rightCoord_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) (hw : 0 < addBW S u.1 u.2.1) (j : Fin S.right.count) :
    AnalyticAt ℝ (fun v => addBRight S v.1 v.2.1 j) u := by
  have hQpos : 0 < addBOuter S u.1 := by
    have hq1 : 1 < addBInner S u.1 := (M.end_bounds hx).2.1
    have h4 := (M.mem_box hx).2.1
    linarith
  have hQ := outer_analytic (S := S) (u := u)
  have hw_an := M.addBW_analytic hx
  have hact := M.action_analytic hx hw
  have hd : AnalyticAt ℝ (fun v => addBRightAmp S v.1 j) u := by
    have hvec : AnalyticAt ℝ (fun v => addBRightAmp S v.1) u :=
      (layRight_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst
    exact analyticAt_pi_iff.mp hvec j
  have hquot : AnalyticAt ℝ (fun v => addBW S v.1 v.2.1 / addBOuter S v.1) u :=
    analyticAt_of_forall_eq (hw_an.div hQ hQpos.ne') (fun _ => rfl)
  have hrpow :=
    AnalyticAt.fun_comp_of_eq
      (f := fun v : Space (bDim S) × ℝ × ℝ => addBW S v.1 v.2.1 / addBOuter S v.1)
      (g := fun t : ℝ => Real.rpow t (S.rightPower j : ℝ))
      (rpow_analyticAt_of_pos (div_pos hw hQpos) (S.rightPower j : ℝ)) hquot rfl
  have hcoef : AnalyticAt ℝ (fun _ : Space (bDim S) × ℝ × ℝ => -(S.right.weight j : ℝ)) u :=
    analyticAt_const
  have hgap := analyticAt_of_forall_eq (hQ.sub hact) (fun _ => rfl)
  have hexp : AnalyticAt ℝ (fun v => Real.exp (-(S.right.weight j : ℝ) *
      (addBOuter S v.1 - action (addBInner S v.1) (addBDelta S v.1) (addBW S v.1 v.2.1)))) u :=
    analyticAt_of_forall_eq ((hcoef.mul hgap).rexp') (fun _ => rfl)
  have hprod := analyticAt_of_forall_eq ((hd.mul hrpow).mul hexp) (fun _ => rfl)
  exact analyticAt_of_forall_eq hprod (fun v => by
    simp only [Pi.mul_apply, addBRight, additiveRightProfiles])

private theorem addBArg_analytic (M : AddBRoom S) {u : Space (bDim S) × ℝ × ℝ}
    (hx : u.1 ∈ M.domain) (hw : 0 < addBW S u.1 u.2.1) :
    AnalyticAt ℝ (fun v => addBArg S v.1 v.2.1 v.2.2) u := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases ?_ ?_ i
  · intro iOne
    refine Fin.addCases ?_ ?_ iOne
    · intro iProfiles
      refine Fin.addCases ?_ ?_ iProfiles
      · intro iSlowLeft
        refine Fin.addCases ?_ ?_ iSlowLeft
        · intro iSlow
          simpa only [addBArg, Fin.append_left] using M.slowCoord_analytic hx hw iSlow
        · intro iLeft
          simpa only [addBArg, Fin.append_left, Fin.append_right] using
            M.leftCoord_analytic hx hw iLeft
      · intro iRight
        simpa only [addBArg, Fin.append_left, Fin.append_right] using
          M.rightCoord_analytic hx hw iRight
    · intro _iState
      have hz : AnalyticAt ℝ (fun v => v.2.2) u :=
        analyticAt_of_forall_eq (analyticAt_snd.comp analyticAt_snd) (fun _ => rfl)
      simpa only [addBArg, Fin.append_left, Fin.append_right] using hz
  · intro iParam
    have hvec : AnalyticAt ℝ (fun v => addBParam S v.1) u :=
      (layParam_analytic _ _ _ _ Set.univ u.1 (Set.mem_univ _)).comp analyticAt_fst
    simpa only [addBArg, Fin.append_right] using analyticAt_pi_iff.mp hvec iParam

private theorem stateDomain_open (M : AddBRoom S) : IsOpen M.stateDomain := by
  let U : Set (Space (bDim S) × ℝ × ℝ) := {u | u.1 ∈ M.domain}
  have hU : IsOpen U := M.domain_open.preimage continuous_fst
  have hW : ContinuousOn (fun u => addBW S u.1 u.2.1) U := by
    intro u hu
    exact (M.addBW_analytic hu).continuousAt.continuousWithinAt
  let V : Set (Space (bDim S) × ℝ × ℝ) :=
    U ∩ (fun u => addBW S u.1 u.2.1) ⁻¹' Ioi 0
  have hV : IsOpen V := hW.isOpen_inter_preimage hU isOpen_Ioi
  have hArg : ContinuousOn (fun u => complexify (addBArg S u.1 u.2.1 u.2.2)) V := by
    intro u hu
    have hx : u.1 ∈ M.domain := hu.1
    have hw : 0 < addBW S u.1 u.2.1 := hu.2
    have hfun : (fun v : Space (bDim S) × ℝ × ℝ => complexify (addBArg S v.1 v.2.1 v.2.2)) =
        fun v => complexifyLinear _ (addBArg S v.1 v.2.1 v.2.2) := by
      funext v
      exact (complexifyLinear_apply (addBArg S v.1 v.2.1 v.2.2)).symm
    rw [hfun]
    have hcomp := ContinuousAt.comp'
      ((complexifyLinear _).continuous.continuousAt)
      (M.addBArg_analytic hx hw).continuousAt
    exact hcomp.continuousWithinAt
  have hfield : IsOpen (V ∩ (fun u => complexify (addBArg S u.1 u.2.1 u.2.2)) ⁻¹'
      S.field.domain) :=
    hArg.isOpen_inter_preimage hV S.field.domain_open
  have hstate : IsOpen {u : Space (bDim S) × ℝ × ℝ | |u.2.2 - S.stateCenter| < S.stateRadius} :=
    isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs continuous_const
  have hset : M.stateDomain =
      (V ∩ (fun u => complexify (addBArg S u.1 u.2.1 u.2.2)) ⁻¹' S.field.domain) ∩
        {u | |u.2.2 - S.stateCenter| < S.stateRadius} := by
    ext u
    simp only [stateDomain, U, V, mem_inter_iff, mem_setOf, mem_preimage, mem_Ioi]
    tauto
  rw [hset]
  exact hfield.inter hstate

private theorem passageField_analytic (M : AddBRoom S) :
    AnalyticOnNhd ℝ (fun u => addBFormula S u.1 u.2.1 u.2.2) M.stateDomain := by
  intro u hu
  have harg := M.addBArg_analytic hu.1 hu.2.1
  have hreal := analyticAt_comp_apply harg (bounded_field_real_analytic S.field _ hu.2.2.1)
  have hcoeff := analyticAt_of_forall_eq
    ((M.end_analytic hu.1).sub (clock_analytic (S := S) (u := u))) (fun v => Pi.sub_apply _ _ v)
  exact analyticAt_of_forall_eq (hcoeff.mul hreal) (fun v => by
    rw [Pi.mul_apply, addBFormula_eq])

private theorem exists_passage (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain) :
    ∃ y : ℝ → ℝ, y 0 = addBState S x ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt y (addBFormula S x t (y t)) t ∧
          |y t - S.stateCenter| < S.stateRadius / 2 := by
  obtain ⟨-, -, -, -, -, hexpP, hexpS⟩ := M.ampFacts
  obtain ⟨-, -, -, -, -, -, hz0, -⟩ := M.mem_box hx
  have hEnd := M.end_bounds hx
  have hLpos : 0 < addBEnd S x - addBInner S x := by linarith [hEnd.2.2.2.1]
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  have hRs : 0 < S.stateRadius := S.stateRadius_positive
  have hBnd : 0 < S.field.bound := S.field.bound_positive
  have hamp0 : 0 < M.amp := M.amp_pos
  let L : ℝ := addBEnd S x - addBInner S x
  let C : ℝ := (2 * S.field.bound / S.profileRadius) *
    Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp
  have hLdef : L = addBEnd S x - addBInner S x := rfl
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have h8 : 8 * C ≤ S.stateRadius / 4 := by
    have hratio : |(additiveBRoomData S).boundRatio| =
        S.field.bound / S.stateRadius := by
      have hnn : 0 ≤ S.field.bound / S.stateRadius :=
        div_nonneg S.field.bound_positive.le S.stateRadius_positive.le
      change |S.field.bound / S.stateRadius| = S.field.bound / S.stateRadius
      exact abs_of_nonneg hnn
    have hstep : 16 * (S.field.bound / S.profileRadius) *
        (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) ≤
        16 * (S.field.bound / S.profileRadius) *
          (S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|))) :=
      mul_le_mul_of_nonneg_left hexpP (by positivity)
    have heq1 : 8 * C = 16 * (S.field.bound / S.profileRadius) *
        (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) := by
      dsimp [C]
      ring
    have heq2 : 16 * (S.field.bound / S.profileRadius) *
        (S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|))) =
        S.field.bound / (4 * (1 + |(additiveBRoomData S).boundRatio|)) := by
      field_simp [hρ.ne']
      ring
    have hfrac : S.field.bound / (1 + S.field.bound / S.stateRadius) ≤ S.stateRadius := by
      have hdenpos : 0 < S.stateRadius + S.field.bound := by linarith [hRs, hBnd]
      have heq : S.field.bound / (1 + S.field.bound / S.stateRadius) =
          S.field.bound * S.stateRadius / (S.stateRadius + S.field.bound) := by
        field_simp [hRs.ne', hdenpos.ne']
      rw [heq, div_le_iff₀ hdenpos]
      nlinarith
    have hlast : S.field.bound / (4 * (1 + S.field.bound / S.stateRadius)) ≤
        S.stateRadius / 4 := by
      have heq : S.field.bound / (4 * (1 + S.field.bound / S.stateRadius)) =
          (S.field.bound / (1 + S.field.bound / S.stateRadius)) / 4 := by
        rw [div_div, mul_comm]
      rw [heq]
      exact div_le_div_of_nonneg_right hfrac (by norm_num)
    calc
      8 * C = 16 * (S.field.bound / S.profileRadius) *
          (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) := heq1
      _ ≤ 16 * (S.field.bound / S.profileRadius) *
          (S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|))) := hstep
      _ = S.field.bound / (4 * (1 + |(additiveBRoomData S).boundRatio|)) := heq2
      _ = S.field.bound / (4 * (1 + S.field.bound / S.stateRadius)) := by rw [hratio]
      _ ≤ S.stateRadius / 4 := hlast
  let lo : ℝ := S.stateCenter - 3 * S.stateRadius / 4
  let hi : ℝ := S.stateCenter + 3 * S.stateRadius / 4
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    linarith [S.stateRadius_positive]
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let tc : ℝ → ℝ := scalarClamp 0 1 h01
  let cl : ℝ → ℝ := scalarClamp lo hi hlohi
  let g : ℝ → ℝ → ℝ := fun t v => addBFormula S x (tc t) (cl v)
  have hclampRoom : ∀ v : ℝ, |cl v - S.stateCenter| ≤ 3 * S.stateRadius / 4 := by
    intro v
    have hv := scalarClamp_mem lo hi hlohi v
    dsimp [cl, lo, hi] at hv ⊢
    rw [mem_Icc] at hv
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]
  have hclampStrict : ∀ v : ℝ, |cl v - S.stateCenter| < S.stateRadius := by
    intro v
    linarith [hclampRoom v, S.stateRadius_positive]
  have hLipK : 0 ≤ L * (8 * S.field.bound / S.stateRadius) := by
    dsimp [L]
    positivity
  let K : ℝ≥0 := ⟨L * (8 * S.field.bound / S.stateRadius), hLipK⟩
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (g t) := by
    intro t _ht
    apply LipschitzWith.of_dist_le_mul
    intro v1 v2
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    have hst : tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 h01 t
    have hprof := M.profile_strict hx hst
    have hz1 : |cl v1 - S.stateCenter| ≤ 3 * S.stateRadius / 4 := hclampRoom v1
    have hz2 : |cl v2 - S.stateCenter| ≤ 3 * S.stateRadius / 4 := hclampRoom v2
    have hR' : 3 * S.stateRadius / 4 < S.stateRadius := by linarith [S.stateRadius_positive]
    have hreal := realValue_state_lip (S := S) (addBSlow S x (tc t)) (addBLeft S x (tc t))
      (addBRight S x (tc t)) (addBParam S x) hprof.1
      (by linarith [hprof.2.1, S.profileRadius_positive])
      (by linarith [hprof.2.2.1, S.profileRadius_positive])
      (lt_trans (M.mem_box hx).2.2.2.2.2.2.2 M.pSlack_small)
      (3 * S.stateRadius / 4) hR' (cl v1) (cl v2) hz1 hz2
    have hbase : |addBFormula S x (tc t) (cl v1) - addBFormula S x (tc t) (cl v2)| ≤
        (L * (2 * S.field.bound / (S.stateRadius - 3 * S.stateRadius / 4))) *
          |cl v1 - cl v2| := by
      rw [addBFormula_eq, addBFormula_eq, ← mul_sub, abs_mul, abs_of_nonneg hLpos.le]
      have hmul := mul_le_mul_of_nonneg_left hreal hLpos.le
      unfold addBArg
      rw [hLdef]
      rw [← mul_assoc] at hmul
      exact hmul
    have hδ : S.stateRadius - 3 * S.stateRadius / 4 = S.stateRadius / 4 := by ring
    have hfac : L * (2 * S.field.bound / (S.stateRadius - 3 * S.stateRadius / 4)) =
        L * (8 * S.field.bound / S.stateRadius) := by
      rw [hδ]
      field_simp [hRs.ne']
      ring
    have hcl : |cl v1 - cl v2| ≤ |v1 - v2| := by
      have hdist := (scalarClamp_lipschitz lo hi hlohi).dist_le_mul v1 v2
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs] at hdist
      rw [NNReal.coe_one, one_mul] at hdist
      simpa [cl] using hdist
    have hmain := hbase.trans (mul_le_mul_of_nonneg_left hcl (by
      rw [hfac]
      exact hLipK))
    rw [hfac] at hmain
    have hcoe : (K : ℝ) = L * (8 * S.field.bound / S.stateRadius) := rfl
    rw [← hcoe] at hmain
    exact hmain
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v
    have hform : ContinuousOn (fun s => addBFormula S x s (cl v)) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hmem := M.state_mem hx hs (hclampStrict v)
      have hAt := (M.passageField_analytic ⟨x, s, cl v⟩ hmem).continuousAt
      have hmap : ContinuousAt (fun s : ℝ => (x, s, cl v)) s :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      have hcomp := ContinuousAt.comp_of_eq
        (f := fun s : ℝ => (x, s, cl v))
        (g := fun u => addBFormula S u.1 u.2.1 u.2.2)
        hAt hmap rfl
      simpa [Function.comp_def] using hcomp.continuousWithinAt
    exact hform.comp (scalarClamp_lipschitz 0 1 h01).continuous.continuousOn
      (fun t _ => scalarClamp_mem 0 1 h01 t)
  have hBound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ (L * S.field.bound : ℝ) := by
    intro t _ht v
    have hst : tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 h01 t
    have hmem := M.arg_mem hx hst (hclampStrict v)
    have hrv : |S.field.realValue (addBArg S x (tc t) (cl v))| ≤ S.field.bound := by
      have hre := Complex.abs_re_le_norm
        (S.field.value (complexify (addBArg S x (tc t) (cl v))))
      have hineq := hre.trans (S.field.bounded _ hmem)
      unfold BoundedAnalyticField.realValue complexify at hineq
      exact hineq
    dsimp [g]
    rw [addBFormula_eq, abs_mul, abs_of_nonneg hLpos.le]
    exact mul_le_mul_of_nonneg_left hrv hLpos.le
  let Lnn : ℝ≥0 := ⟨L * S.field.bound, by dsimp [L]; positivity⟩
  obtain ⟨y, hy0, hy⟩ := exists_scalar_solution_on_unit_interval g Lnn K hLip hcont
    (fun t ht v => by
      have hbnd := hBound t ht v
      have hcoe : (Lnn : ℝ) = L * S.field.bound := rfl
      simpa [hcoe] using hbnd) (addBState S x)
  have hdecay : ∀ t ∈ Icc (0 : ℝ) 1,
      |g t (y t)| ≤ L * C * (Real.exp (-(L * t) / 4) + Real.exp (-(L * (1 - t)) / 4)) := by
    intro t ht
    have htc : tc t = t := scalarClamp_eq_self 0 1 h01 ht
    have hprof := M.profile_strict hx ht
    have hbox := M.mem_box hx
    have hpb := M.profile_bounds hx ht
    have hmass : 0 ≤ addBPowerMass (additiveBRoomData S) := addBPowerMass_nonneg _
    have hone : (1 : ℝ) ≤ Real.exp (addBPowerMass (additiveBRoomData S)) :=
      Real.one_le_exp hmass
    have he1pos : 0 < Real.exp (-(addBW S x t - addBInner S x) / 4) := Real.exp_pos _
    have he2pos : 0 < Real.exp (-(addBEnd S x - addBW S x t) / 4) := Real.exp_pos _
    have hleftLt : ‖addBLeft S x t‖ < M.amp * Real.exp (-(addBW S x t - addBInner S x) / 4) :=
      lt_of_le_of_lt hpb.2.2.2.1 (mul_lt_mul_of_pos_right hbox.2.2.2.2.1 he1pos)
    have hrightLt : ‖addBRight S x t‖ < Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp *
        Real.exp (-(addBEnd S x - addBW S x t) / 4) := by
      have h1 : Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ <
          Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
        mul_lt_mul_of_pos_left hbox.2.2.2.2.2.1 (Real.exp_pos _)
      exact lt_of_le_of_lt hpb.2.2.2.2 (mul_lt_mul_of_pos_right h1 he2pos)
    have hleftScale : M.amp * Real.exp (-(addBW S x t - addBInner S x) / 4) ≤
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp *
          Real.exp (-(addBW S x t - addBInner S x) / 4) := by
      have := mul_le_mul_of_nonneg_right hone
        (mul_nonneg M.amp_pos.le he1pos.le)
      simpa [mul_assoc, one_mul] using this
    set e1 : ℝ := Real.exp (-(L * t) / 4)
    set e2 : ℝ := Real.exp (-(L * (1 - t)) / 4)
    have he1 : Real.exp (-(addBW S x t - addBInner S x) / 4) = e1 := by
      have : addBW S x t - addBInner S x = L * t := by
        dsimp [addBW, L]
        ring
      rw [this]
    have he2 : Real.exp (-(addBEnd S x - addBW S x t) / 4) = e2 := by
      have : addBEnd S x - addBW S x t = L * (1 - t) := by
        dsimp [addBW, L]
        ring
      rw [this]
    have hsle : ‖addBLeft S x t‖ ⊔ ‖addBRight S x t‖ ≤
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2) := by
      apply max_le
      · calc
          ‖addBLeft S x t‖ ≤ M.amp * Real.exp (-(addBW S x t - addBInner S x) / 4) :=
            le_of_lt hleftLt
          _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp *
              Real.exp (-(addBW S x t - addBInner S x) / 4) := hleftScale
          _ = Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e1 := by rw [he1]
          _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e1 +
              Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e2 :=
            le_add_of_nonneg_right (by positivity)
          _ = Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2) := by ring
      · calc
          ‖addBRight S x t‖ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e2 := by
            rw [← he2]
            exact le_of_lt hrightLt
          _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e1 +
              Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e2 :=
            le_add_of_nonneg_left (by positivity)
          _ = Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2) := by ring
    have hfast := fast_value_le (S := S) (addBSlow S x t) (addBLeft S x t) (addBRight S x t)
      (cl (y t)) (addBParam S x) hprof.1 hprof.2.1 hprof.2.2.1 (hclampStrict (y t))
      (lt_trans hbox.2.2.2.2.2.2.2 M.pSlack_small)
    have hrv : |S.field.realValue (addBArg S x t (cl (y t)))| ≤
        (2 * S.field.bound / S.profileRadius) *
          (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2)) := by
      calc
        |S.field.realValue (addBArg S x t (cl (y t)))| ≤
            (2 * S.field.bound / S.profileRadius) * (‖addBLeft S x t‖ ⊔ ‖addBRight S x t‖) := by
          simpa [addBArg] using hfast
        _ ≤ (2 * S.field.bound / S.profileRadius) *
            (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2)) :=
          mul_le_mul_of_nonneg_left hsle (by positivity)
    have hg : |g t (y t)| = L * |S.field.realValue (addBArg S x t (cl (y t)))| := by
      dsimp [g]
      rw [htc, addBFormula_eq, abs_mul, abs_of_nonneg hLpos.le]
    rw [hg]
    have hmul := mul_le_mul_of_nonneg_left hrv hLpos.le
    simpa [C, mul_assoc, mul_left_comm, mul_comm] using hmul
  let Φ : ℝ → ℝ := fun s => 4 * C * (1 - Real.exp (-(L * s) / 4)) +
    4 * C * (Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4))
  let Φ' : ℝ → ℝ := fun s =>
    L * C * (Real.exp (-(L * s) / 4) + Real.exp (-(L * (1 - s)) / 4))
  have hΦ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t _ht
    simpa [Φ, Φ'] using barrier_deriv L C t
  have hdis := displacement_le_of_deriv_le 1 y (fun t => g t (y t)) Φ Φ' hy hΦ hdecay
  have hΦ0 : Φ 0 = 0 := by
    unfold Φ
    have hzero : -(L * (0 : ℝ)) / 4 = 0 := by ring
    have htail : -(L * (1 - 0)) / 4 = -L / 4 := by ring
    rw [hzero, htail, Real.exp_zero]
    ring
  have hΦle : ∀ t ∈ Icc (0 : ℝ) 1, Φ t ≤ 8 * C := by
    intro t ht
    have he1arg : -(L * t) / 4 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hLpos.le ht.1)) (by norm_num)
    have he1 : Real.exp (-(L * t) / 4) ≤ 1 := by
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr he1arg
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have he2arg : -(L * (1 - t)) / 4 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hLpos.le ht')) (by norm_num)
    have he2 : Real.exp (-(L * (1 - t)) / 4) ≤ 1 := by
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr he2arg
    have ha : 1 - Real.exp (-(L * t) / 4) ≤ 1 := by
      have : 0 ≤ Real.exp (-(L * t) / 4) := (Real.exp_pos _).le
      linarith
    have hb : Real.exp (-(L * (1 - t)) / 4) - Real.exp (-L / 4) ≤ 1 := by
      have : 0 ≤ Real.exp (-L / 4) := (Real.exp_pos _).le
      linarith
    have h4C : 0 ≤ 4 * C := mul_nonneg (by norm_num) hCnonneg
    have hA : 4 * C * (1 - Real.exp (-(L * t) / 4)) ≤ 4 * C := by
      have h := mul_le_mul_of_nonneg_left ha h4C
      rw [mul_one] at h
      exact h
    have hB : 4 * C * (Real.exp (-(L * (1 - t)) / 4) - Real.exp (-L / 4)) ≤ 4 * C := by
      have h := mul_le_mul_of_nonneg_left hb h4C
      rw [mul_one] at h
      exact h
    dsimp [Φ]
    linarith
  have htube : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius / 2 := by
    intro t ht
    have hmove : |y t - y 0| ≤ 8 * C := by
      have hdis' := hdis t ht
      rw [hΦ0, sub_zero] at hdis'
      exact hdis'.trans (hΦle t ht)
    have hstart : |y 0 - S.stateCenter| < S.stateRadius / 4 := by
      rw [hy0]
      exact lt_of_lt_of_le hz0 (M.inRad_le.trans (by linarith [S.stateRadius_positive]))
    have htri : |y t - S.stateCenter| ≤ |y t - y 0| + |y 0 - S.stateCenter| := by
      have hsum : (y t - y 0) + (y 0 - S.stateCenter) = y t - S.stateCenter := by ring
      have hineq := abs_add_le (y t - y 0) (y 0 - S.stateCenter)
      rw [hsum] at hineq
      exact hineq
    linarith
  refine ⟨y, hy0, fun t ht => ?_⟩
  have htc : tc t = t := scalarClamp_eq_self 0 1 h01 ht
  have habs : |y t - S.stateCenter| ≤ 3 * S.stateRadius / 4 :=
    le_trans (le_of_lt (htube t ht)) (by linarith [S.stateRadius_positive])
  have hcl : cl (y t) = y t := by
    apply scalarClamp_eq_self
    dsimp [lo, hi]
    rw [mem_Icc]
    have hsplit := abs_le.mp habs
    exact ⟨by linarith [hsplit.1], by linarith [hsplit.2]⟩
  have heq : g t (y t) = addBFormula S x t (y t) := by
    dsimp only [g]
    rw [htc, hcl]
  exact ⟨heq ▸ hy t ht, htube t ht⟩

open Classical in
private def passage (M : AddBRoom S) (x : Space (bDim S)) (t : ℝ) : ℝ :=
  if hx : x ∈ M.domain then (M.exists_passage hx).choose t else 0

private theorem passage_spec (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain) :
    passage M x 0 = addBState S x ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (passage M x) (addBFormula S x t (passage M x t)) t ∧
          |passage M x t - S.stateCenter| < S.stateRadius / 2 := by
  have he : passage M x = (M.exists_passage hx).choose := by
    funext t
    simp only [passage, dite_eq_left hx]
  rw [he]
  exact (M.exists_passage hx).choose_spec

private theorem passage_stateDomain (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (x, t, passage M x t) ∈ M.stateDomain := by
  have hhalf := ((M.passage_spec hx).2 t ht).2
  exact M.state_mem hx ht (lt_of_lt_of_le hhalf (by linarith [S.stateRadius_positive]))

private theorem passage_unique (M : AddBRoom S) {x : Space (bDim S)} (hx : x ∈ M.domain)
    (y : ℝ → ℝ) (hy0 : y 0 = addBState S x)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula S x t (y t)) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius) :
    EqOn y (passage M x) (Icc (0 : ℝ) 1) := by
  have hyc : ContinuousOn y (Icc (0 : ℝ) 1) := fun t ht =>
    (hy t ht).continuousAt.continuousWithinAt
  have hpc : ContinuousOn (passage M x) (Icc (0 : ℝ) 1) := fun t ht =>
    (((M.passage_spec hx).2 t ht).1).continuousAt.continuousWithinAt
  have hyAbs : ContinuousOn (fun t => |y t - S.stateCenter|) (Icc (0 : ℝ) 1) :=
    (hyc.sub continuousOn_const).abs
  have hpAbs : ContinuousOn (fun t => |passage M x t - S.stateCenter|) (Icc (0 : ℝ) 1) :=
    (hpc.sub continuousOn_const).abs
  obtain ⟨tY, htY, hmaxY⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hyAbs
  obtain ⟨tP, htP, hmaxP⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hpAbs
  let mY : ℝ := |y tY - S.stateCenter|
  let mP : ℝ := |passage M x tP - S.stateCenter|
  have hmY : mY < S.stateRadius := hb tY htY
  have hmP : mP < S.stateRadius := by
    have := ((M.passage_spec hx).2 tP htP).2
    linarith [S.stateRadius_positive]
  let r : ℝ := max mY mP
  have hr : r < S.stateRadius := max_lt hmY hmP
  have hLpos : 0 < addBEnd S x - addBInner S x := by linarith [(M.end_bounds hx).2.2.2.1]
  have hKnn : 0 ≤ (addBEnd S x - addBInner S x) *
      (2 * S.field.bound / (S.stateRadius - r)) := by
    have hgap : 0 < S.stateRadius - r := by linarith
    have hBnd : 0 ≤ S.field.bound := S.field.bound_positive.le
    positivity
  let K : ℝ≥0 := ⟨(addBEnd S x - addBInner S x) *
    (2 * S.field.bound / (S.stateRadius - r)), hKnn⟩
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (fun z => addBFormula S x t z)
      (Icc (S.stateCenter - r) (S.stateCenter + r)) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z1 hz1 z2 hz2
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hprof := M.profile_strict hx htI
    have hbox := M.mem_box hx
    have hz1a : |z1 - S.stateCenter| ≤ r := by
      rw [mem_Icc] at hz1
      rw [abs_le]
      constructor <;> linarith
    have hz2a : |z2 - S.stateCenter| ≤ r := by
      rw [mem_Icc] at hz2
      rw [abs_le]
      constructor <;> linarith
    have hreal := realValue_state_lip (S := S) (addBSlow S x t) (addBLeft S x t)
      (addBRight S x t) (addBParam S x) hprof.1
      (by linarith [hprof.2.1, S.profileRadius_positive])
      (by linarith [hprof.2.2.1, S.profileRadius_positive])
      (lt_trans hbox.2.2.2.2.2.2.2 M.pSlack_small) r hr z1 z2 hz1a hz2a
    rw [addBFormula_eq, addBFormula_eq, ← mul_sub, abs_mul, abs_of_nonneg hLpos.le]
    have hmul := mul_le_mul_of_nonneg_left hreal hLpos.le
    unfold addBArg
    rw [← mul_assoc] at hmul
    have hcoe : (K : ℝ) = (addBEnd S x - addBInner S x) *
        (2 * S.field.bound / (S.stateRadius - r)) := rfl
    rw [← hcoe] at hmul
    exact hmul
  have hyTube : ∀ t ∈ Ico (0 : ℝ) 1, y t ∈ Icc (S.stateCenter - r) (S.stateCenter + r) := by
    intro t ht
    have hle : |y t - S.stateCenter| ≤ mY :=
      (isMaxOn_iff.mp hmaxY) t (Ico_subset_Icc_self ht)
    have hle' : |y t - S.stateCenter| ≤ r := hle.trans (le_max_left _ _)
    rw [mem_Icc]
    rw [abs_le] at hle'
    constructor <;> linarith
  have hpTube : ∀ t ∈ Ico (0 : ℝ) 1,
      passage M x t ∈ Icc (S.stateCenter - r) (S.stateCenter + r) := by
    intro t ht
    have hle : |passage M x t - S.stateCenter| ≤ mP :=
      (isMaxOn_iff.mp hmaxP) t (Ico_subset_Icc_self ht)
    have hle' : |passage M x t - S.stateCenter| ≤ r := hle.trans (le_max_right _ _)
    rw [mem_Icc]
    rw [abs_le] at hle'
    constructor <;> linarith
  have h0 : y 0 = passage M x 0 := by rw [hy0, (M.passage_spec hx).1]
  exact ODE_solution_unique_of_mem_Icc_right (a := (0 : ℝ)) (b := 1) hLip hyc
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hyTube hpc
    (fun t ht => (((M.passage_spec hx).2 t (Ico_subset_Icc_self ht)).1).hasDerivWithinAt)
    hpTube h0

private theorem vecProj_continuous :
    Continuous (fun w : Space (bDim S) × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)))

private theorem vecDomain_open (M : AddBRoom S) : IsOpen M.vecDomain := by
  have hset : M.vecDomain =
      (fun w : Space (bDim S) × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) ⁻¹' M.stateDomain := by
    ext w
    simp [vecDomain]
  rw [hset]
  exact M.stateDomain_open.preimage vecProj_continuous

private theorem vecProj_analytic (w : Space (bDim S) × ℝ × Space 1) :
    AnalyticAt ℝ (fun w : Space (bDim S) × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) w :=
  analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).analyticAt
      _).comp (analyticAt_snd.comp analyticAt_snd)))

private theorem vecField_analytic (M : AddBRoom S) :
    AnalyticOnNhd ℝ (addBVecField S) M.vecDomain := by
  intro w hw
  have hmem : (w.1, w.2.1, w.2.2 0) ∈ M.stateDomain := by simpa [vecDomain] using hw
  apply AnalyticAt.pi
  intro _
  have hform := analyticAt_comp_apply (vecProj_analytic (S := S) w)
    (M.passageField_analytic _ hmem)
  exact analyticAt_of_forall_eq hform (fun _ => rfl)

private theorem passage_flow (M : AddBRoom S) {x₀ : Space (bDim S)} (hx₀ : x₀ ∈ M.domain) :
    ∃ (U : Set (Space (bDim S) × Space 1)) (Φ : (Space (bDim S) × Space 1) × ℝ → Space 1),
      IsOpen U ∧ (x₀, fun _ : Fin 1 => addBState S x₀) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x) ∧
      (∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
        (p, t, Φ ((p, x), t)) ∈ M.vecDomain ∧
        HasDerivAt (fun s => Φ ((p, x), s)) (addBVecField S (p, t, Φ ((p, x), t))) t) := by
  obtain ⟨hs0, hs⟩ := M.passage_spec hx₀
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (x₀, t, fun _ : Fin 1 => passage M x₀ t) ∈ M.vecDomain := by
    intro t ht
    simpa [vecDomain] using M.passage_stateDomain hx₀ ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s (_ : Fin 1) => passage M x₀ s)
        (addBVecField S (x₀, t, fun _ : Fin 1 => passage M x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    simpa [addBVecField] using (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    LocalAnalyticFlows.analytic_ode_dependence (bDim S) 1 M.vecDomain M.vecDomain_open
      (addBVecField S) M.vecField_analytic x₀ (fun s _ => passage M x₀ s) hroom hderiv
  refine ⟨U, Φ, hU, ?_, hΦ, hinit, hode⟩
  have hinitState : (fun _ : Fin 1 => passage M x₀ 0) = fun _ : Fin 1 => addBState S x₀ := by
    funext _
    exact hs0
  simpa [hinitState] using hbase

private theorem flow_eq (M : AddBRoom S) {U : Set (Space (bDim S) × Space 1)}
    {Φ : (Space (bDim S) × Space 1) × ℝ → Space 1}
    (hinit : ∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x)
    (hode : ∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
      (p, t, Φ ((p, x), t)) ∈ M.vecDomain ∧
      HasDerivAt (fun s => Φ ((p, x), s)) (addBVecField S (p, t, Φ ((p, x), t))) t)
    {x : Space (bDim S)} (hx : x ∈ M.domain)
    (hxU : (x, fun _ : Fin 1 => addBState S x) ∈ U) :
    Φ ((x, fun _ : Fin 1 => addBState S x), 1) 0 = passage M x 1 := by
  have huniq := M.passage_unique hx (fun s => Φ ((x, fun _ => addBState S x), s) 0)
    (by rw [hinit x _ hxU])
    (fun t ht => by
      simpa [addBVecField] using hasDerivAt_pi.mp (hode x _ hxU t ht).2 0)
    (fun t ht => by
      have hmem : (x, t, Φ ((x, fun _ : Fin 1 => addBState S x), t) 0) ∈ M.stateDomain := by
        simpa [vecDomain] using (hode x _ hxU t ht).1
      exact hmem.2.2.2)
  exact huniq ⟨zero_le_one, le_rfl⟩

private theorem passage_transfer_analytic (M : AddBRoom S) :
    AnalyticOnNhd ℝ (fun x => passage M x 1) M.domain := by
  intro x₀ hx₀
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ := M.passage_flow hx₀
  have hinp_an : ∀ x, AnalyticAt ℝ (fun x : Space (bDim S) =>
      (x, fun _ : Fin 1 => addBState S x)) x := by
    intro x
    exact analyticAt_id.prod (AnalyticAt.pi fun _ =>
      layState_analytic _ _ _ _ Set.univ x (Set.mem_univ _))
  have hinp_c : Continuous (fun x : Space (bDim S) => (x, fun _ : Fin 1 => addBState S x)) :=
    continuous_iff_continuousAt.mpr fun x => (hinp_an x).continuousAt
  let V : Set (Space (bDim S)) :=
    M.domain ∩ (fun x => (x, fun _ : Fin 1 => addBState S x)) ⁻¹' U
  have hVopen : IsOpen V := M.domain_open.inter (hU.preimage hinp_c)
  have hx₀V : x₀ ∈ V := ⟨hx₀, hbase⟩
  have hloc : (fun x => Φ ((x, fun _ : Fin 1 => addBState S x), 1) 0) =ᶠ[𝓝 x₀]
      fun x => passage M x 1 := by
    filter_upwards [hVopen.mem_nhds hx₀V] with x hx
    exact M.flow_eq hinit hode hx.1 hx.2
  have han : AnalyticAt ℝ (fun x => Φ ((x, fun _ : Fin 1 => addBState S x), 1) 0) x₀ := by
    have hpair : AnalyticAt ℝ (fun x : Space (bDim S) =>
        ((x, fun _ : Fin 1 => addBState S x), (1 : ℝ))) x₀ :=
      (hinp_an x₀).prod analyticAt_const
    have hcomp := analyticAt_comp_apply hpair
      (hΦ ((x₀, fun _ : Fin 1 => addBState S x₀), 1)
        ⟨hx₀V.2, right_mem_Icc.mpr zero_le_one⟩)
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

private theorem passage_input_deriv_ne (M : AddBRoom S) {x₀ : Space (bDim S)}
    (hx₀ : x₀ ∈ M.domain) :
    deriv (fun y => passage M (withStateB S x₀ y) 1) (addBState S x₀) ≠ 0 := by
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ := M.passage_flow hx₀
  set y₀ := addBState S x₀ with hy₀
  have hne := Hilbert16.BoxKernels.flow_state_deriv_ne M.vecDomain (addBVecField S)
    M.vecField_analytic U Φ hU hΦ hinit hode x₀ y₀ (by simpa [hy₀] using hbase)
  have hcU : Continuous fun y : ℝ => (x₀, fun _ : Fin 1 => y) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hev : ∀ᶠ y in 𝓝 y₀, (x₀, fun _ : Fin 1 => y) ∈ U ∧ withStateB S x₀ y ∈ M.domain := by
    have h0 : withStateB S x₀ y₀ ∈ M.domain := by
      rw [hy₀, withStateB_self]
      exact hx₀
    have h1 : ∀ᶠ y in 𝓝 y₀, (x₀, fun _ : Fin 1 => y) ∈ U :=
      hcU.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [hy₀] using hbase))
    have h2 : ∀ᶠ y in 𝓝 y₀, withStateB S x₀ y ∈ M.domain :=
      (withStateB_continuous (S := S) x₀).continuousAt.preimage_mem_nhds (M.domain_open.mem_nhds h0)
    exact h1.and h2
  have hloc : (fun y => Φ ((x₀, fun _ : Fin 1 => y), 1) 0) =ᶠ[𝓝 y₀]
      fun y => passage M (withStateB S x₀ y) 1 := by
    filter_upwards [hev] with y hy
    obtain ⟨hyU, hyD⟩ := hy
    have hin : addBState S (withStateB S x₀ y) = y := (withStateB_blocks (S := S) x₀ y).2.2.2.2.2.2.1
    have huniq := M.passage_unique hyD (fun s => Φ ((x₀, fun _ => y), s) 0)
      (by rw [hinit x₀ _ hyU, hin])
      (fun t ht => by
        have hderiv := hasDerivAt_pi.mp (hode x₀ _ hyU t ht).2 0
        have hEq : addBVecField S (x₀, t, Φ ((x₀, fun _ : Fin 1 => y), t)) 0 =
            addBFormula S (withStateB S x₀ y) t (Φ ((x₀, fun _ : Fin 1 => y), t) 0) := by
          rw [addBVecField, withStateB_formula]
        exact hEq ▸ hderiv)
      (fun t ht => by
        have hmem : (x₀, t, Φ ((x₀, fun _ : Fin 1 => y), t) 0) ∈ M.stateDomain := by
          simpa [vecDomain] using (hode x₀ _ hyU t ht).1
        exact hmem.2.2.2)
    exact huniq ⟨zero_le_one, le_rfl⟩
  rw [← hloc.deriv_eq]
  exact hne

private theorem room_domain_eq (M : AddBRoom S) :
    (admitBoxKernel S.slow.count S.left.count S.right.count S.ordinaryDimension M.thr M.amp
      M.inRad M.pSlack S.stateCenter S.parameterCenter M.amp_pos M.inRad_pos
      M.pSlack_pos).domain = M.domain := by
  rfl

end AddBRoom

/-- Every room of a residual additive spec carries an actual scalar kernel on its admitted
box whose residual additive certificate holds literally with the additive layout and the
numbers of the room, whose transfer is the end value of every solution of the residual
additive equation staying in the state disk, with nonzero derivative in the input state,
and with a uniform state tube about every passage.
Source: 06-additive.tex:62-103,129-170. -/
theorem AddBRoom.exists_kernel {S : AdditiveBSpec} (M : AddBRoom S) :
    ∃ (K : ScalarKernel (bDim S)) (C : AdditiveBCertificate K S),
      C.layout = additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension ∧
      C.threshold = M.thr ∧ C.amplitude = M.amp ∧ C.inputRadius = M.inRad ∧
      C.parameterSlack = M.pSlack ∧
      K.domain = M.domain ∧
      (∀ x ∈ K.domain, ∀ y : ℝ → ℝ, y 0 = addBState S x →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula S x t (y t)) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius) →
        K.transfer x = y 1) ∧
      (∀ x ∈ K.domain, deriv (fun y => K.transfer (withStateB S x y)) (addBState S x) ≠ 0) ∧
      UniformKernelStateRoom K := by
  let s := S.slow.count
  let e := S.left.count
  let h := S.right.count
  let o := S.ordinaryDimension
  obtain ⟨-, hquart, hampP, hampQuarter, hthr, -, -⟩ := AddBRoom.ampFacts (S := S) M
  let K0 := admitBoxKernel s e h o M.thr M.amp M.inRad M.pSlack S.stateCenter S.parameterCenter
    M.amp_pos M.inRad_pos M.pSlack_pos
  let K : ScalarKernel (bDim S) := { K0 with
    stateDomain := M.stateDomain
    stateDomain_open := AddBRoom.stateDomain_open (S := S) M
    field := fun u => addBFormula S u.1 u.2.1 u.2.2
    field_analytic := AddBRoom.passageField_analytic (S := S) M
    solution := AddBRoom.passage (S := S) M
    solution_initial := fun p hp => (AddBRoom.passage_spec (S := S) M hp).1
    solution_room := fun p hp t ht => AddBRoom.passage_stateDomain (S := S) M hp ht
    solution_derivative := fun p hp t ht => ((AddBRoom.passage_spec (S := S) M hp).2 t ht).1
    transfer := fun x => AddBRoom.passage (S := S) M x 1
    transfer_identity := fun _ _ => rfl
    transfer_analytic := AddBRoom.passage_transfer_analytic (S := S) M }
  have hdom : K.domain = M.domain := by
    dsimp [K, K0]
    exact AddBRoom.room_domain_eq (S := S) M
  let C : AdditiveBCertificate K S := {
    kind_eq := rfl
    layout := additiveLayout s e h o
    threshold := M.thr
    threshold_large := lt_of_le_of_lt (le_max_left (1 : ℝ) (addBThr (additiveBRoomData S)))
      M.thr_large
    amplitude := M.amp
    amplitude_positive := M.amp_pos
    amplitude_small := lt_min hampP hampQuarter
    inputRadius := M.inRad
    inputRadius_positive := M.inRad_pos
    inputRadius_small := lt_of_le_of_lt M.inRad_le (by linarith [S.stateRadius_positive])
    parameterSlack := M.pSlack
    parameterSlack_positive := M.pSlack_pos
    parameterSlack_small := M.pSlack_small
    outerEndpoint := certOuterEndpoint s e h o
    endpoint_analytic := certOuterEndpoint_analytic s e h o M.thr M.amp hthr hquart M.inRad
      M.pSlack S.stateCenter S.parameterCenter
    endpoint := by
      intro x hx
      have hbox := AddBRoom.mem_box (S := S) M (hdom ▸ hx)
      have h1 : (1 : ℝ) < addBInner S x :=
        lt_trans (lt_of_le_of_lt (le_max_left (1 : ℝ) (addBThr (additiveBRoomData S)))
          M.thr_large) hbox.1
      have hδ : |addBDelta S x| < 1 / 4 := lt_trans hbox.2.2.1 hampQuarter
      simp only [additiveLayout_clock, additiveLayout_outer, additiveLayout_action]
      exact certOuterEndpoint_spec s e h o x h1 hbox.2.1 hδ
    admitted := by
      intro x
      simp only [additiveLayout_clock, additiveLayout_outer, additiveLayout_action,
        additiveLayout_slow, additiveLayout_left, additiveLayout_right, additiveLayout_state,
        additiveLayout_param]
      exact Iff.rfl
    input_identity := by
      intro x _
      simp only [additiveLayout_state]
      rfl
    trajectory_room := by
      intro x hx t ht
      have hlt := ((AddBRoom.passage_spec (S := S) M (hdom ▸ hx)).2 t ht).2
      linarith [S.stateRadius_positive]
    field_identity := by
      intro x t z _ _
      rfl }
  refine ⟨K, C, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact hdom
  · intro x hx y hy0 hy hb
    have hxM : x ∈ M.domain := hdom ▸ hx
    exact ((AddBRoom.passage_unique (S := S) M hxM y hy0 hy hb) ⟨zero_le_one, le_rfl⟩).symm
  · intro x hx
    have hxM : x ∈ M.domain := hdom ▸ hx
    simpa [K] using AddBRoom.passage_input_deriv_ne (S := S) M hxM
  · refine ⟨S.stateRadius / 2, by linarith [S.stateRadius_positive], ?_⟩
    intro x hx t ht z hz
    have hxM : x ∈ M.domain := hdom ▸ hx
    have hsol := ((AddBRoom.passage_spec (S := S) M hxM).2 t ht).2
    have htri : |z - S.stateCenter| < S.stateRadius := by
      have hsplit : z - S.stateCenter =
          (z - K.solution x t) + (K.solution x t - S.stateCenter) := by ring
      have hle := abs_add_le (z - K.solution x t) (K.solution x t - S.stateCenter)
      rw [← hsplit] at hle
      have hsol' : |K.solution x t - S.stateCenter| < S.stateRadius / 2 := by
        simpa [K] using hsol
      linarith
    exact AddBRoom.state_mem (S := S) M hxM ht htri

end Hilbert16.PowerAnnuli

