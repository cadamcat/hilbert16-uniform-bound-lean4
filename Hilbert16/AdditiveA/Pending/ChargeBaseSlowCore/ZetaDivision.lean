import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
/-! # Division by the first small argument -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The partial derivative of an analytic function in a fixed direction is analytic. -/
private lemma zeta_analyticAt_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {p : E} (hF : AnalyticAt ℂ F p) (v : E) :
    AnalyticAt ℂ (fun q => fderiv ℂ F q v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hF.fderiv

/-- Chain rule for a complex differentiable function along a real path. -/
private lemma zeta_hasDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {γ : ℝ → E} {v : E} {s : ℝ} (hF : DifferentiableAt ℂ F (γ s))
    (hγ : HasDerivAt γ v s) : HasDerivAt (fun t => F (γ t)) (fderiv ℂ F (γ s) v) s :=
  (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγ

/-- Fundamental theorem of calculus along a real path with constant velocity. -/
private lemma zeta_integral_fderiv_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {γ : ℝ → E} {v : E} (hγ : ∀ s, HasDerivAt γ v s)
    (hF : ∀ s ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F (γ s)) :
    ∫ s in (0:ℝ)..1, fderiv ℂ F (γ s) v = F (γ 1) - F (γ 0) := by
  have hcont : ContinuousOn (fun s => fderiv ℂ F (γ s) v) (uIcc (0:ℝ) 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact (((zeta_analyticAt_partial (hF s hs) v).continuousAt).comp
      (hγ s).continuousAt).continuousWithinAt
  have hderiv : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => F (γ t)) (fderiv ℂ F (γ s) v) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact zeta_hasDerivAt_comp (hF s hs).differentiableAt (hγ s)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Derivative of the affine line that replaces the first coordinate by a complex variable. -/
private lemma zeta_hasDerivAt_line {n : ℕ} (ζ : Fin 5 → ℂ) (w : ComplexSpace n)
    (e0 : Fin 5 → ℂ) (z : ℂ) :
    HasDerivAt (fun t : ℂ => (ζ + (t - ζ 0) • e0, w)) (e0, (0 : ComplexSpace n)) z := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const z w)
  have h1 : HasDerivAt (fun t : ℂ => t - ζ 0) 1 z := (hasDerivAt_id' z).sub_const (ζ 0)
  have h2 := (h1.smul_const e0).const_add ζ
  simpa using h2

/-- Cauchy estimate for the derivative of a complex differentiable function along a line. -/
private lemma zeta_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {ℓ : ℂ → E} {v : E} (hℓ : ∀ t, HasDerivAt ℓ v t) {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (hdiff : ∀ t ∈ Metric.closedBall c R, DifferentiableAt ℂ F (ℓ t))
    (hC : ∀ t ∈ Metric.sphere c R, ‖F (ℓ t)‖ ≤ C) :
    ‖fderiv ℂ F (ℓ c) v‖ ≤ C / R := by
  have hf : ∀ t ∈ Metric.ball c R, HasDerivAt (fun t => F (ℓ t)) (fderiv ℂ F (ℓ t) v) t := by
    intro t ht
    exact (hdiff t (Metric.ball_subset_closedBall ht)).hasFDerivAt.comp_hasDerivAt t (hℓ t)
  have hd : DiffContOnCl ℂ (fun t => F (ℓ t)) (Metric.ball c R) := by
    refine ⟨fun t ht => (hf t ht).differentiableAt.differentiableWithinAt, fun t ht => ?_⟩
    exact ((hdiff t (Metric.closure_ball_subset_closedBall ht)).continuousAt.comp
      (hℓ t).continuousAt).continuousWithinAt
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd (fun t ht => hC t ht)
  rwa [(hf c (Metric.mem_ball_self hR)).deriv] at key

/-- Multiplication of a complex number by a real number in `[0, 1]` does not increase its norm. -/
private lemma zeta_norm_mul_real_le {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (z : ℂ) :
    ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- Replacing the first coordinate of a point of a polydisc by any complex number of modulus
below the radius keeps the point in the polydisc. -/
private lemma zeta_slide_mem_ball {ρ : ℝ} {ζ e0 : Fin 5 → ℂ} (he0 : e0 = Pi.single 0 1)
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ) {t : ℂ} (ht : ‖t‖ < ρ) :
    ζ + (t - ζ 0) • e0 ∈ Metric.ball (0 : Fin 5 → ℂ) ρ := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) ht
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hζ ⊢
  intro i
  by_cases hi : i = 0
  · subst hi
    simpa [he0] using ht
  · simpa [he0, hi] using hζ i

/-- The point with first coordinate `s ζ 0` lies in the polydisc when `ζ` does, for `s ∈ [0,1]`. -/
private lemma zeta_pt_mem {ρ : ℝ} {ζ e0 : Fin 5 → ℂ} (he0 : e0 = Pi.single 0 1)
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ζ + (((s : ℂ) * ζ 0) - ζ 0) • e0 ∈ Metric.ball (0 : Fin 5 → ℂ) ρ := by
  refine zeta_slide_mem_ball he0 hζ ?_
  have h0 : ‖ζ 0‖ < ρ := lt_of_le_of_lt (norm_le_pi_norm ζ 0) (mem_ball_zero_iff.1 hζ)
  exact lt_of_le_of_lt (zeta_norm_mul_real_le hs (ζ 0)) h0

/-- Points of a closed disc of radius `(ρ - ρ')/2` around a point of modulus below `ρ'` have
modulus below `ρ`. -/
private lemma zeta_norm_lt_of_closedBall {ρ' ρ R : ℝ} {c t : ℂ} (hρρ : ρ' < ρ) (hc : ‖c‖ < ρ')
    (hR : R = (ρ - ρ') / 2) (ht : t ∈ Metric.closedBall c R) : ‖t‖ < ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at ht
  have h := norm_sub_norm_le t c
  rw [hR] at ht
  linarith

/-- Analyticity of the product map `(ζ, w) ↦ Fin.append ζ w`. -/
private lemma zeta_analyticAt_append {n m : ℕ} (p : (Fin n → ℂ) × (Fin m → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin m → ℂ) => (Fin.append q.1 q.2 : Fin (n + m) → ℂ)) p := by
  refine analyticAt_pi_iff.2 fun i => ?_
  induction i using Fin.addCases with
  | left k =>
    simp only [Fin.append_left]
    exact (((ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ)).comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ))).analyticAt p
  | right k =>
    simp only [Fin.append_right]
    exact (((ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℂ] ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ))).analyticAt p

/-- Parametric integrals of partial derivatives of an analytic function along a family of
paths are analytic near every parameter whose whole path stays in the analyticity set. -/
private lemma zeta_exists_nhds_integral {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : E → ℂ} {W : Set E} (hW : IsOpen W)
    (hFa : ∀ p ∈ W, AnalyticAt ℂ F p) {v : E} {Pth : ℝ → ComplexSpace m → E}
    (hPc : Continuous fun z : ℝ × ComplexSpace m => Pth z.1 z.2)
    (hPa : ∀ (s : ℝ) (x : ComplexSpace m), AnalyticAt ℂ (Pth s) x)
    {x0 : ComplexSpace m} (hx0 : ∀ s ∈ Icc (0:ℝ) 1, Pth s x0 ∈ W) :
    ∃ V : Set (ComplexSpace m), IsOpen V ∧ x0 ∈ V ∧
      AnalyticOnNhd ℂ (fun x => ∫ s in (0:ℝ)..1, fderiv ℂ F (Pth s x) v) V := by
  have hcont' : Continuous fun z : ComplexSpace m × ℝ => Pth z.2 z.1 :=
    hPc.comp continuous_swap
  have hopen : IsOpen {z : ComplexSpace m × ℝ | Pth z.2 z.1 ∈ W} := hW.preimage hcont'
  have htube : ∀ᶠ x in nhds x0, ∀ s ∈ Icc (0:ℝ) 1, Pth s x ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun x s => Pth s x ∈ W) (fun s hs => hopen.mem_nhds (hx0 s hs))
  have hmem : ∀ x ∈ interior {x : ComplexSpace m | ∀ s ∈ Icc (0:ℝ) 1, Pth s x ∈ W},
      ∀ s ∈ Icc (0:ℝ) 1, Pth s x ∈ W := fun x hx => interior_subset hx
  have hG : Hilbert16.AdditivePrimitives.ParamAnalytic
      (interior {x : ComplexSpace m | ∀ s ∈ Icc (0:ℝ) 1, Pth s x ∈ W})
      (fun s x => fderiv ℂ F (Pth s x) v) 0 1 := by
    refine ⟨fun s hs x hx => ?_, fun p hp => ?_⟩
    · exact (zeta_analyticAt_partial (hFa _ (hmem x hx s hs)) v).comp (hPa s x)
    · have hout : ContinuousAt (fun q => fderiv ℂ F q v) (Pth p.1 p.2) :=
        (zeta_analyticAt_partial (hFa _ (hmem p.2 hp.2 p.1 hp.1)) v).continuousAt
      have hA : ContinuousAt (fun z : ℝ × ComplexSpace m => fderiv ℂ F (Pth z.1 z.2) v) p :=
        hout.comp (f := fun z : ℝ × ComplexSpace m => Pth z.1 z.2) hPc.continuousAt
      exact hA.continuousWithinAt
  exact ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.2 htube,
    hG.analyticOnNhd_integral isOpen_interior zero_le_one⟩

/-- A function analytic on a polydisc times an open set, bounded, and vanishing where `ζ 0 = 0`, is `ζ 0` times an analytic
function bounded on a smaller polydisc.
Proof sketch: `h ζ w := ∫_0^1 (∂/∂ζ₀) g (t ζ 0, ζ 1, …, ζ 4, w) dt` (fundamental theorem along `t ↦ (t ζ 0, …)`, `g = 0` at
`t = 0`), analytic as a parametric integral of an analytic integrand (or: `h = g / ζ 0` off `ζ 0 = 0` and the `dslope` in `ζ 0`
on it, analytic by Hartogs-free one-variable removable singularity with parameters via the Cauchy integral
`h ζ w = (2πi)⁻¹ ∮_{|t| = ρ''} g (t, ζ', w) / (t (t - ζ 0)) dt` for `|ζ 0| < ρ''`). Bound: for `‖ζ‖ < ρ'`, the Cauchy-integral
formula on `|t| = ρ''` with `ρ' < ρ'' < ρ` gives `‖h‖ ≤ M₀ / (ρ'' (ρ'' - ρ'))`. Source: `06-additive.tex:1079–1089`. -/
theorem exists_zeta_division {a : ℕ} {U : Set (ComplexSpace a)} {ρ ρ' M₀ : ℝ} (hρ' : 0 < ρ')
    (hρρ : ρ' < ρ) (g : (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (hg : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => g p.1 p.2) (Metric.ball 0 ρ ×ˢ U))
    (hbd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ, ∀ w ∈ U, ‖g ζ w‖ ≤ M₀)
    (hzero : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ, ∀ w ∈ U, ζ 0 = 0 → g ζ w = 0) :
    ∃ (h : (Fin 5 → ℂ) → ComplexSpace a → ℂ) (M : ℝ), 0 < M ∧
      AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => h p.1 p.2) (Metric.ball 0 ρ ×ˢ U) ∧
      (∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ', ∀ w ∈ U, ‖h ζ w‖ ≤ M) ∧
      ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ, ∀ w ∈ U, g ζ w = ζ 0 * h ζ w := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin 5 → ℂ) × ComplexSpace a → ℂ, ∀ p, F p = g p.1 p.2 :=
    ⟨fun p => g p.1 p.2, fun p => rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : Fin 5 → ℂ, e0 = Pi.single 0 1 := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (ρ - ρ') / 2 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; linarith
  have hFg : ∀ (ζ : Fin 5 → ℂ) (w : ComplexSpace a), F (ζ, w) = g ζ w :=
    fun ζ w => hF (ζ, w)
  have hFa : ∀ p ∈ Metric.ball (0 : Fin 5 → ℂ) ρ ×ˢ U, AnalyticAt ℂ F p := by
    have hFeq : F = fun p => g p.1 p.2 := funext hF
    rw [hFeq]
    exact hg
  obtain ⟨Pth, hPth⟩ : ∃ Pth : ℝ → ComplexSpace (5 + a) → (Fin 5 → ℂ) × ComplexSpace a,
      ∀ (s : ℝ) (x : ComplexSpace (5 + a)), Pth s x =
        ((fun i : Fin 5 => x (Fin.castAdd a i))
            + (((s : ℂ) * x (Fin.castAdd a (0 : Fin 5)) - x (Fin.castAdd a (0 : Fin 5))) • e0),
          fun j : Fin a => x (Fin.natAdd 5 j)) :=
    ⟨fun s x => ((fun i : Fin 5 => x (Fin.castAdd a i))
            + (((s : ℂ) * x (Fin.castAdd a (0 : Fin 5)) - x (Fin.castAdd a (0 : Fin 5))) • e0),
          fun j : Fin a => x (Fin.natAdd 5 j)), fun s x => rfl⟩
  have hPathEq : ∀ (s : ℝ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      Pth s (Fin.append ζ w) = (ζ + (((s : ℂ) * ζ 0) - ζ 0) • e0, w) := by
    intro s ζ w
    rw [hPth]
    simp only [Fin.append_left, Fin.append_right]
  have hPc : Continuous fun z : ℝ × ComplexSpace (5 + a) => Pth z.1 z.2 := by
    have hfun : (fun z : ℝ × ComplexSpace (5 + a) => Pth z.1 z.2) = fun z =>
        ((fun i : Fin 5 => z.2 (Fin.castAdd a i))
            + (((z.1 : ℂ) * z.2 (Fin.castAdd a (0 : Fin 5)) - z.2 (Fin.castAdd a (0 : Fin 5)))
              • e0),
          fun j : Fin a => z.2 (Fin.natAdd 5 j)) :=
      funext fun z => hPth z.1 z.2
    rw [hfun]
    fun_prop
  have hPa : ∀ (s : ℝ) (x : ComplexSpace (5 + a)), AnalyticAt ℂ (Pth s) x := by
    intro s x
    have hfun : Pth s = fun y : ComplexSpace (5 + a) =>
        ((fun i : Fin 5 => y (Fin.castAdd a i))
            + (((s : ℂ) * y (Fin.castAdd a (0 : Fin 5)) - y (Fin.castAdd a (0 : Fin 5))) • e0),
          fun j : Fin a => y (Fin.natAdd 5 j)) :=
      funext fun y => hPth s y
    rw [hfun]
    have hcoord : AnalyticAt ℂ (fun y : ComplexSpace (5 + a) => y (Fin.castAdd a (0 : Fin 5))) x :=
      (ContinuousLinearMap.proj (Fin.castAdd a (0 : Fin 5)) :
        ComplexSpace (5 + a) →L[ℂ] ℂ).analyticAt x
    apply AnalyticAt.prod
    · apply AnalyticAt.add
      · exact analyticAt_pi_iff.2 fun i => (ContinuousLinearMap.proj (Fin.castAdd a i) :
          ComplexSpace (5 + a) →L[ℂ] ℂ).analyticAt x
      · have hsc : AnalyticAt ℂ (fun y : ComplexSpace (5 + a) =>
            (s : ℂ) * y (Fin.castAdd a (0 : Fin 5)) - y (Fin.castAdd a (0 : Fin 5))) x :=
          (analyticAt_const.mul hcoord).sub hcoord
        exact AnalyticAt.smul hsc analyticAt_const
    · exact analyticAt_pi_iff.2 fun j => (ContinuousLinearMap.proj (Fin.natAdd 5 j) :
        ComplexSpace (5 + a) →L[ℂ] ℂ).analyticAt x
  refine ⟨fun ζ w => ∫ s in (0:ℝ)..1, fderiv ℂ F (Pth s (Fin.append ζ w))
      (e0, (0 : ComplexSpace a)), |M₀| / R + 1,
    add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hR.le) one_pos, ?_, ?_, ?_⟩
  · -- analyticity on the product
    intro p hp
    have hpath : ∀ s ∈ Icc (0:ℝ) 1, Pth s (Fin.append p.1 p.2) ∈
        {q : (Fin 5 → ℂ) × ComplexSpace a | AnalyticAt ℂ F q} := by
      intro s hs
      rw [hPathEq]
      exact hFa _ (Set.mk_mem_prod (zeta_pt_mem he0 hp.1 hs) hp.2)
    obtain ⟨V, -, hxV, hVan⟩ := zeta_exists_nhds_integral (F := F)
      (W := {q : (Fin 5 → ℂ) × ComplexSpace a | AnalyticAt ℂ F q}) (isOpen_analyticAt ℂ F)
      (fun q hq => hq) (v := (e0, (0 : ComplexSpace a))) (x0 := Fin.append p.1 p.2) hPc hPa hpath
    exact AnalyticAt.comp (f := fun q : (Fin 5 → ℂ) × ComplexSpace a =>
      (Fin.append q.1 q.2 : ComplexSpace (5 + a))) (x := p) (hVan _ hxV)
      (zeta_analyticAt_append p)
  · -- the bound on the smaller polydisc
    intro ζ hζ w hw
    have hζρ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ :=
      mem_ball_zero_iff.2 (lt_trans (mem_ball_zero_iff.1 hζ) hρρ)
    have hnorm : ‖ζ‖ < ρ' := mem_ball_zero_iff.1 hζ
    have hpt : ∀ s ∈ Icc (0:ℝ) 1,
        ‖fderiv ℂ F (ζ + (((s : ℂ) * ζ 0) - ζ 0) • e0, w) (e0, (0 : ComplexSpace a))‖ ≤ M₀ / R := by
      intro s hs
      have hc : ‖(s : ℂ) * ζ 0‖ < ρ' :=
        lt_of_le_of_lt (zeta_norm_mul_real_le hs (ζ 0)) (lt_of_le_of_lt (norm_le_pi_norm ζ 0) hnorm)
      have hdiff : ∀ t ∈ Metric.closedBall ((s : ℂ) * ζ 0) R,
          DifferentiableAt ℂ F (ζ + (t - ζ 0) • e0, w) := fun t ht =>
        (hFa _ (Set.mk_mem_prod
          (zeta_slide_mem_ball he0 hζρ (zeta_norm_lt_of_closedBall hρρ hc hRdef ht)) hw)).differentiableAt
      have hC : ∀ t ∈ Metric.sphere ((s : ℂ) * ζ 0) R, ‖F (ζ + (t - ζ 0) • e0, w)‖ ≤ M₀ := by
        intro t ht
        rw [hFg]
        exact hbd _ (zeta_slide_mem_ball he0 hζρ
          (zeta_norm_lt_of_closedBall hρρ hc hRdef (Metric.sphere_subset_closedBall ht))) w hw
      exact zeta_norm_fderiv_le (F := F) (ℓ := fun t : ℂ => (ζ + (t - ζ 0) • e0, w))
        (zeta_hasDerivAt_line ζ w e0) hR hdiff hC
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (C := M₀ / R)
      (f := fun s : ℝ => fderiv ℂ F (ζ + (((s : ℂ) * ζ 0) - ζ 0) • e0, w)
        (e0, (0 : ComplexSpace a)))
      (fun s hs => hpt s (by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact Set.Ioc_subset_Icc_self hs))
    show ‖∫ s in (0:ℝ)..1, fderiv ℂ F (Pth s (Fin.append ζ w)) (e0, (0 : ComplexSpace a))‖
      ≤ |M₀| / R + 1
    simp only [hPathEq]
    calc _ ≤ M₀ / R * |(1:ℝ) - 0| := hint
      _ ≤ |M₀| / R + 1 := by
        rw [sub_zero, abs_one, mul_one]
        have : M₀ / R ≤ |M₀| / R := div_le_div_of_nonneg_right (le_abs_self M₀) hR.le
        linarith
  · -- the factorisation through the first coordinate
    intro ζ hζ w hw
    have hζρ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) ρ := hζ
    have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Pth s (Fin.append ζ w))
        (ζ 0 • (e0, (0 : ComplexSpace a))) s := by
      intro s
      have hfun : (fun s : ℝ => Pth s (Fin.append ζ w)) =
          fun s : ℝ => (ζ + (((s : ℂ) * ζ 0) - ζ 0) • e0, w) :=
        funext fun s => hPathEq s ζ w
      rw [hfun]
      have hs1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
        simpa using (hasDerivAt_id' s).ofReal_comp
      have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) * ζ 0) - ζ 0) (ζ 0) s := by
        have := (hs1.mul_const (ζ 0)).sub_const (ζ 0)
        simpa using this
      have h2 : HasDerivAt (fun s : ℝ => ζ + (((s : ℂ) * ζ 0) - ζ 0) • e0) (ζ 0 • e0) s := by
        have := (h1.smul_const e0).const_add ζ
        simpa using this
      have h3 := h2.prodMk (hasDerivAt_const s w)
      simpa [Prod.smul_mk] using h3
    have hF' : ∀ s ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F ((fun s : ℝ => Pth s (Fin.append ζ w)) s) := by
      intro s hs
      show AnalyticAt ℂ F (Pth s (Fin.append ζ w))
      rw [hPathEq]
      exact hFa _ (Set.mk_mem_prod (zeta_pt_mem he0 hζρ hs) hw)
    have key := zeta_integral_fderiv_path hγ hF'
    have key3 : ∫ s in (0:ℝ)..1,
        fderiv ℂ F (Pth s (Fin.append ζ w)) (ζ 0 • (e0, (0 : ComplexSpace a)))
          = ζ 0 * ∫ s in (0:ℝ)..1, fderiv ℂ F (Pth s (Fin.append ζ w)) (e0, (0 : ComplexSpace a)) := by
      simp only [map_smul, smul_eq_mul]
      exact intervalIntegral.integral_const_mul _ _
    have e1 : Pth 1 (Fin.append ζ w) = (ζ, w) := by
      rw [hPathEq]
      simp
    have e0' : F (Pth 0 (Fin.append ζ w)) = 0 := by
      rw [hPathEq, hFg]
      apply hzero _ (zeta_pt_mem he0 hζρ (s := 0) ⟨le_rfl, zero_le_one⟩) w hw
      simp [he0]
    rw [key3, e1, e0', hFg, sub_zero] at key
    show g ζ w = ζ 0 * ∫ s in (0:ℝ)..1, fderiv ℂ F (Pth s (Fin.append ζ w)) (e0, (0 : ComplexSpace a))
    exact key.symm

end Hilbert16.AdditiveA
