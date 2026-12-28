import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Taylor coefficients in one variable of functions analytic in parameters -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric

/- Proof sketch. Repeatedly apply the joint Fréchet derivative in the direction `(0, 1)`. Each
result stays analytic on the product domain, and restriction to `x ↦ (x, 0)` gives the Taylor
coefficient in the parameter. On every smaller disk of radius `s < r`, the Cauchy integral formula
and the circle integral norm estimate give the coefficient bound `M / s ^ k`; let `s` tend to `r`.
The Taylor expansion on the disk follows from `Complex.hasSum_taylorSeries_on_ball`. -/
private theorem paramTaylor_cauchy_coeff_bound_small {f : ℂ → ℂ} {r M s : ℝ}
    (hs : 0 < s) (hsr : s < r)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r))
    (hM : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ M)
    (k : ℕ) : ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ M / s ^ k := by
  have hclosed : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) r := by
    intro z hz
    have hz' : ‖z‖ ≤ s := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simpa [Metric.mem_ball, dist_zero_right] using hz'.trans_lt hsr
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) s) :=
    hf.differentiableOn.diffContOnCl_ball hclosed
  have hformula := hd.circleIntegral_one_div_sub_center_pow_smul hs k
  have hpoint : ∀ z ∈ sphere (0 : ℂ) s,
      ‖(1 / (z - 0) ^ (k + 1) : ℂ) • f z‖ ≤ M / s ^ (k + 1) := by
    intro z hz
    have hzNorm : ‖z‖ = s := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzball : z ∈ ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hzNorm ▸ hsr
    have hfactor : ‖(1 / (z - 0) ^ (k + 1) : ℂ)‖ = 1 / s ^ (k + 1) := by
      rw [norm_div, norm_one, norm_pow, sub_zero, hzNorm]
    calc
      ‖(1 / (z - 0) ^ (k + 1) : ℂ) • f z‖ =
          ‖(1 / (z - 0) ^ (k + 1) : ℂ)‖ * ‖f z‖ := norm_smul _ _
      _ = (1 / s ^ (k + 1)) * ‖f z‖ := by rw [hfactor]
      _ ≤ (1 / s ^ (k + 1)) * M :=
        mul_le_mul_of_nonneg_left (hM z hzball) (by positivity)
      _ = M / s ^ (k + 1) := by ring
  have hInt : ‖∮ z in C((0 : ℂ), s), (1 / (z - 0) ^ (k + 1) : ℂ) • f z‖ ≤
      2 * Real.pi * s * (M / s ^ (k + 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hs.le hpoint
  let A : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hA : A ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have hfact : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hformula' : ∮ z in C((0 : ℂ), s), (1 / (z - 0) ^ (k + 1) : ℂ) • f z =
      (A / (k.factorial : ℂ)) * iteratedDeriv k f 0 := by
    simpa [A, smul_eq_mul] using hformula
  have hcoeff : iteratedDeriv k f 0 / (k.factorial : ℂ) =
      A⁻¹ * ∮ z in C((0 : ℂ), s), (1 / (z - 0) ^ (k + 1) : ℂ) • f z := by
    calc
      iteratedDeriv k f 0 / (k.factorial : ℂ) =
          A⁻¹ * ((A / (k.factorial : ℂ)) * iteratedDeriv k f 0) := by
            field_simp [hA, hfact]
      _ = _ := by rw [hformula']
  have hAnorm : ‖A⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [A, norm_inv, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ =
        ‖A⁻¹ * ∮ z in C((0 : ℂ), s), (1 / (z - 0) ^ (k + 1) : ℂ) • f z‖ := by rw [hcoeff]
    _ = ‖A⁻¹‖ * ‖∮ z in C((0 : ℂ), s), (1 / (z - 0) ^ (k + 1) : ℂ) • f z‖ := norm_mul _ _
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s * (M / s ^ (k + 1))) := by
      rw [hAnorm]
      exact mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = M / s ^ k := by
      field_simp [hs.ne', Real.pi_ne_zero]
      rw [pow_succ]
      ring

private theorem paramTaylor_cauchy_coeff_bound {f : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r))
    (hM : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ M / r ^ k := by
  let s : ℕ → ℝ := fun n => r - r / ((n : ℝ) + 2)
  have hden : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hfrac : Filter.Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    hden.const_div_atTop r
  have hsT : Filter.Tendsto s Filter.atTop (nhds r) := by
    simpa [s] using (tendsto_const_nhds.sub hfrac)
  have hs_pos : ∀ n, 0 < s n := by
    intro n
    dsimp [s]
    apply sub_pos.mpr
    have hdenom : (1 : ℝ) < (n : ℝ) + 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hr]
  have hs_lt : ∀ n, s n < r := by
    intro n
    dsimp [s]
    have : 0 < r / ((n : ℝ) + 2) := div_pos hr (by positivity)
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => M / s n ^ k) Filter.atTop (nhds (M / r ^ k)) := by
    have hc : ContinuousAt (fun t : ℝ => M / t ^ k) r :=
      continuousAt_const.div (continuousAt_id.pow k) (pow_ne_zero k hr.ne')
    exact hc.tendsto.comp hsT
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n =>
      paramTaylor_cauchy_coeff_bound_small (hs_pos n) (hs_lt n) hf hM k)

private noncomputable def paramTaylorPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (g : E × ℂ → ℂ) : E × ℂ → ℂ :=
  match k with
  | 0 => g
  | n + 1 => fun p => fderiv ℂ (paramTaylorPartial n g) p (0, (1 : ℂ))

private theorem paramTaylorPartial_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set (E × ℂ)} (hS : IsOpen S) {g : E × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g S) (k : ℕ) :
    AnalyticOnNhd ℂ (paramTaylorPartial k g) S := by
  induction k with
  | zero => simpa [paramTaylorPartial] using hg
  | succ k ih =>
    have hderiv := ih.fderiv_of_isOpen hS
    let ev : ((E × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ((ContinuousLinearMap.apply ℂ (E := E × ℂ) ℂ) (0, (1 : ℂ)))
    simpa [paramTaylorPartial, Function.comp_def, ev, ContinuousLinearMap.apply_apply] using
      ev.comp_analyticOnNhd hderiv

private theorem paramTaylorPartial_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set (E × ℂ)} (hS : IsOpen S) {g : E × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g S) :
    ∀ (k : ℕ) (p : E × ℂ), p ∈ S →
      paramTaylorPartial k g p = iteratedDeriv k (fun z : ℂ => g (p.1, z)) p.2 := by
  intro k
  induction k with
  | zero => intro p hp; rfl
  | succ k ih =>
    intro p hp
    rcases p with ⟨x, y⟩
    have hPA : AnalyticOnNhd ℂ (paramTaylorPartial k g) S :=
      paramTaylorPartial_analytic hS hg k
    have hF : HasFDerivAt (paramTaylorPartial k g)
        (fderiv ℂ (paramTaylorPartial k g) (x, y)) (x, y) :=
      (hPA (x, y) hp).differentiableAt.hasFDerivAt
    have hcurveF : HasFDerivAt (fun z : ℂ => (x, z))
        ((0 : ℂ →L[ℂ] E).prod (ContinuousLinearMap.id ℂ ℂ)) y := by
      simpa using (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have hcurve : HasDerivAt (fun z : ℂ => (x, z)) (0, (1 : ℂ)) y := by
      simpa using hcurveF.hasDerivAt
    have hcomp := hF.comp_hasDerivAt y hcurve
    have hder : deriv (fun z : ℂ => paramTaylorPartial k g (x, z)) y =
        paramTaylorPartial (k + 1) g (x, y) := by
      simpa [paramTaylorPartial, Function.comp_def] using hcomp.deriv
    have hopen : IsOpen ((fun z : ℂ => (x, z)) ⁻¹' S) := hS.preimage (by fun_prop)
    have hEq : (fun z : ℂ => paramTaylorPartial k g (x, z)) =ᶠ[nhds y]
        (fun z : ℂ => iteratedDeriv k (fun w : ℂ => g (x, w)) z) := by
      filter_upwards [hopen.mem_nhds hp] with z hz
      exact ih (x, z) hz
    calc
      paramTaylorPartial (k + 1) g (x, y) = deriv (fun z : ℂ => paramTaylorPartial k g (x, z)) y :=
        hder.symm
      _ = deriv (fun z : ℂ => iteratedDeriv k (fun w : ℂ => g (x, w)) z) y := hEq.deriv_eq
      _ = iteratedDeriv (k + 1) (fun w : ℂ => g (x, w)) y := by rw [iteratedDeriv_succ]

/-- The Taylor coefficients at `0` of a function analytic jointly with parameters on
`U × ball 0 r` and bounded by `M` are analytic in the parameters, bounded by `M / r ^ k`,
and sum to the function on the ball. -/
theorem param_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {r M : ℝ} (hr : 0 < r)
    {f : E → ℂ → ℂ} (hf : AnalyticOnNhd ℂ (fun p : E × ℂ => f p.1 p.2) (U ×ˢ ball 0 r))
    (hM : ∀ x ∈ U, ∀ y ∈ ball (0 : ℂ) r, ‖f x y‖ ≤ M) :
    (∀ k, AnalyticOnNhd ℂ (fun x => iteratedDeriv k (f x) 0 / (k.factorial : ℂ)) U) ∧
      (∀ x ∈ U, ∀ k, ‖iteratedDeriv k (f x) 0 / (k.factorial : ℂ)‖ ≤ M / r ^ k) ∧
      ∀ x ∈ U, ∀ y ∈ ball (0 : ℂ) r,
        HasSum (fun k => iteratedDeriv k (f x) 0 / (k.factorial : ℂ) * y ^ k) (f x y) := by
  let g : E × ℂ → ℂ := fun p => f p.1 p.2
  have hS : IsOpen (U ×ˢ ball (0 : ℂ) r) := hU.prod isOpen_ball
  have hparts := paramTaylorPartial_analytic hS hf
  have hslice_analytic (x : E) (hx : x ∈ U) :
      AnalyticOnNhd ℂ (f x) (ball (0 : ℂ) r) := by
    exact AnalyticOnNhd.comp₂ hf analyticOnNhd_const analyticOnNhd_id
      (fun y hy => ⟨hx, hy⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hcoef : AnalyticOnNhd ℂ (fun x : E => paramTaylorPartial k g (x, 0)) U :=
      AnalyticOnNhd.comp₂ (hparts k) analyticOnNhd_id analyticOnNhd_const
        (fun x hx => ⟨hx, mem_ball_self hr⟩)
    have hcoef' := hcoef.div_const (c := (k.factorial : ℂ))
    apply hcoef'.congr hU
    intro x hx
    have hjet := paramTaylorPartial_slice hS hf k (x, 0) ⟨hx, mem_ball_self hr⟩
    simpa [g] using congrArg (fun z : ℂ => z / (k.factorial : ℂ)) hjet
  · intro x hx k
    exact paramTaylor_cauchy_coeff_bound hr (hslice_analytic x hx)
      (fun y hy => hM x hx y hy) k
  · intro x hx y hy
    have hsum := Complex.hasSum_taylorSeries_on_ball
      (f := f x) (c := 0) (r := r) (hslice_analytic x hx).differentiableOn hy
    simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hsum

end Hilbert16.AdditiveA
