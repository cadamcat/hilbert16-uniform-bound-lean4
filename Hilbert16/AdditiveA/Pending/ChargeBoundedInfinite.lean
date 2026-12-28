import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
/-! # The bounded inner clock transition from the infinite-anchor profile jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ}

section ChargeBoundedMachinery

open Filter Metric

private lemma additiveWideClockRoom_to_clockRoom_of_norm_large
    {θ s α B : ℝ} {upper : Bool} {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ s α upper)
    (hqB : ‖q‖ ≤ B) (hQ : 4 * B < ‖Q‖) :
    (q, Q) ∈ additiveAClockRoom θ s α upper := by
  rcases hqQ with ⟨hθ, hratio, hslope, hqside, hQside⟩
  refine ⟨hθ, ?_, hslope, hqside, hQside⟩
  calc
    4 * ‖q‖ ≤ 4 * B := mul_le_mul_of_nonneg_left hqB (by norm_num)
    _ < ‖Q‖ := hQ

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
private theorem chargeParamTaylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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


/-- Tail of a convergent series with a summable majorant. -/
private theorem chargeTaylor_tail {f : ℕ → ℂ} {S : ℂ} {b : ℕ → ℝ} (hS : HasSum f S)
    (hb : ∀ n, ‖f n‖ ≤ b n) (hbs : Summable b) (K : ℕ) :
    ‖S - ∑ n ∈ Finset.range K, f n‖ ≤ ∑' n, b (n + K) := by
  have h1 : HasSum (fun n => f (n + K)) (S - ∑ n ∈ Finset.range K, f n) :=
    (hasSum_nat_add_iff' K).mpr hS
  have hbs' : Summable (fun n => b (n + K)) := (summable_nat_add_iff K).mpr hbs
  have hsumn : Summable (fun n => ‖f (n + K)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hb (n + K)) hbs'
  rw [← h1.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumn).trans
    (Summable.tsum_le_tsum (fun n => hb (n + K)) hsumn hbs')

/-- Geometric tail bound with ratio at most one half. -/
private theorem chargeGeom_tail {ε M : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 0 ≤ M)
    (K : ℕ) : ∑' n : ℕ, M * ε ^ (n + K) ≤ 2 * M * ε ^ K := by
  have hfun : (fun n : ℕ => M * ε ^ (n + K)) = fun n => (M * ε ^ K) * ε ^ n := by
    funext n; rw [pow_add]; ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hε0 (by linarith)]
  have hpos : 0 ≤ M * ε ^ K := mul_nonneg hM (pow_nonneg hε0 K)
  have hinv : (1 - ε)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc M * ε ^ K * (1 - ε)⁻¹ ≤ M * ε ^ K * 2 := mul_le_mul_of_nonneg_left hinv hpos
    _ = 2 * M * ε ^ K := by ring

/-- The Taylor coefficient of order `(k, l)` at `0` in `(s, t)` of `F x s t`, as a function of
`x`: the `l`-th coefficient in `t` of the `k`-th coefficient in `s` of `F x · t`. -/
private noncomputable def chargeTaylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ → ℂ → ℂ) (k l : ℕ) (x : E) : ℂ :=
  iteratedDeriv l (fun t => iteratedDeriv k (fun s => F x s t) 0 / (k.factorial : ℂ)) 0 /
    (l.factorial : ℂ)

/-- Two-variable Taylor expansion with parameters. A function `F x s t`, analytic jointly in
`((x, t), s)` on `(U × ball 0 ρ) × ball 0 ρ` and bounded by `M`, has Taylor coefficients
`c k l x` in `(s, t)`, analytic in `x`, bounded by `M / ρ^k / ρ^l`, whose truncation error at
total degree `K` is at most `2 (K + 1) M θ^K` with `θ = (‖s‖ + ‖t‖) / ρ`, for `s, t` in the
half balls. -/
private theorem chargeTaylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {ρ M : ℝ} (hρ : 0 < ρ)
    {F : E → ℂ → ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun p : (E × ℂ) × ℂ => F p.1.1 p.2 p.1.2)
      ((U ×ˢ ball (0 : ℂ) ρ) ×ˢ ball (0 : ℂ) ρ))
    (hM : ∀ x ∈ U, ∀ s ∈ ball (0 : ℂ) ρ, ∀ t ∈ ball (0 : ℂ) ρ, ‖F x s t‖ ≤ M) :
    (∀ k l, AnalyticOnNhd ℂ (fun x => chargeTaylorCoeff F k l x) U) ∧
      (∀ k l, ∀ x ∈ U, ‖chargeTaylorCoeff F k l x‖ ≤ M / ρ ^ k / ρ ^ l) ∧
      (∀ K : ℕ, ∀ x ∈ U, ∀ s ∈ ball (0 : ℂ) (ρ / 2), ∀ t ∈ ball (0 : ℂ) (ρ / 2),
        ‖F x s t - ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range (K - k),
          chargeTaylorCoeff F k l x * s ^ k * t ^ l‖ ≤
          2 * ((K : ℝ) + 1) * M * ((‖s‖ + ‖t‖) / ρ) ^ K) := by
  have hVopen : IsOpen (U ×ˢ ball (0 : ℂ) ρ) := hU.prod isOpen_ball
  have hM0 : ∀ x ∈ U, 0 ≤ M := fun x hx =>
    (norm_nonneg _).trans (hM x hx 0 (mem_ball_self hρ) 0 (mem_ball_self hρ))
  -- Step 1: Taylor expansion in `s`, with parameters `(x, t)`.
  obtain ⟨A1, A2, A3⟩ := chargeParamTaylor (E := E × ℂ) (f := fun p s => F p.1 s p.2)
    hVopen hρ hF (fun p hp s hs => hM p.1 hp.1 s hs p.2 hp.2)
  set a : ℕ → E × ℂ → ℂ :=
    fun k p => iteratedDeriv k (fun s => F p.1 s p.2) 0 / (k.factorial : ℂ) with ha
  have A1' : ∀ k, AnalyticOnNhd ℂ (a k) (U ×ˢ ball (0 : ℂ) ρ) := fun k => A1 k
  have A2' : ∀ k, ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ‖a k p‖ ≤ M / ρ ^ k :=
    fun k p hp => A2 p hp k
  have A3' : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ∀ s ∈ ball (0 : ℂ) ρ,
      HasSum (fun k => a k p * s ^ k) (F p.1 s p.2) := fun p hp s hs => A3 p hp s hs
  -- Step 2: for each `k`, Taylor expansion of `a k (x, ·)` in `t`.
  have step2 : ∀ k : ℕ, (∀ l, AnalyticOnNhd ℂ
      (fun x => iteratedDeriv l (fun t => a k (x, t)) 0 / (l.factorial : ℂ)) U) ∧
      (∀ l, ∀ x ∈ U, ‖iteratedDeriv l (fun t => a k (x, t)) 0 / (l.factorial : ℂ)‖ ≤
        M / ρ ^ k / ρ ^ l) ∧
      (∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) ρ,
        HasSum (fun l => iteratedDeriv l (fun t' => a k (x, t')) 0 / (l.factorial : ℂ) * t ^ l)
          (a k (x, t))) := by
    intro k
    obtain ⟨B1, B2, B3⟩ := chargeParamTaylor (E := E) (f := fun x t => a k (x, t)) hU hρ
      (A1' k) (fun x hx t ht => A2' k (x, t) ⟨hx, ht⟩)
    exact ⟨fun l => B1 l, fun l x hx => B2 x hx l, fun x hx t ht => B3 x hx t ht⟩
  have hd1 : ∀ k l, AnalyticOnNhd ℂ (fun x => chargeTaylorCoeff F k l x) U :=
    fun k l => (step2 k).1 l
  have hd2 : ∀ k l, ∀ x ∈ U, ‖chargeTaylorCoeff F k l x‖ ≤ M / ρ ^ k / ρ ^ l :=
    fun k l x hx => (step2 k).2.1 l x hx
  have hd3 : ∀ k, ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) ρ,
      HasSum (fun l => chargeTaylorCoeff F k l x * t ^ l) (a k (x, t)) :=
    fun k x hx t ht => (step2 k).2.2 x hx t ht
  refine ⟨hd1, hd2, ?_⟩
  intro K x hx s hs t ht
  have hs' : ‖s‖ < ρ / 2 := by simpa [mem_ball, dist_zero_right] using hs
  have ht' : ‖t‖ < ρ / 2 := by simpa [mem_ball, dist_zero_right] using ht
  have hsρ : s ∈ ball (0 : ℂ) ρ := Metric.ball_subset_ball (by linarith) hs
  have htρ : t ∈ ball (0 : ℂ) ρ := Metric.ball_subset_ball (by linarith) ht
  have hxt : (x, t) ∈ U ×ˢ ball (0 : ℂ) ρ := ⟨hx, htρ⟩
  have hM0x : 0 ≤ M := hM0 x hx
  set ε : ℝ := ‖s‖ / ρ with hεdef
  set τ : ℝ := ‖t‖ / ρ with hτdef
  set θ : ℝ := (‖s‖ + ‖t‖) / ρ with hθdef
  have hε0 : 0 ≤ ε := div_nonneg (norm_nonneg _) hρ.le
  have hτ0 : 0 ≤ τ := div_nonneg (norm_nonneg _) hρ.le
  have hε : ε ≤ 1 / 2 := by
    rw [hεdef, div_le_iff₀ hρ]; linarith
  have hτ : τ ≤ 1 / 2 := by
    rw [hτdef, div_le_iff₀ hρ]; linarith
  have hεθ : ε ≤ θ := by
    rw [hεdef, hθdef]; exact div_le_div_of_nonneg_right (by linarith [norm_nonneg t]) hρ.le
  have hτθ : τ ≤ θ := by
    rw [hτdef, hθdef]; exact div_le_div_of_nonneg_right (by linarith [norm_nonneg s]) hρ.le
  have hθ0 : 0 ≤ θ := le_trans hε0 hεθ
  -- Term 1: the Taylor expansion in `s`.
  have T1 : ‖F x s t - ∑ k ∈ Finset.range K, a k (x, t) * s ^ k‖ ≤ 2 * M * ε ^ K := by
    have hb : ∀ k, ‖a k (x, t) * s ^ k‖ ≤ M * ε ^ k := by
      intro k
      rw [norm_mul, norm_pow]
      calc ‖a k (x, t)‖ * ‖s‖ ^ k ≤ (M / ρ ^ k) * ‖s‖ ^ k :=
            mul_le_mul_of_nonneg_right (A2' k (x, t) hxt) (by positivity)
        _ = M * ε ^ k := by rw [hεdef, div_pow]; ring
    have hbs : Summable (fun k : ℕ => M * ε ^ k) :=
      (summable_geometric_of_lt_one hε0 (by linarith)).mul_left M
    have := chargeTaylor_tail (f := fun k => a k (x, t) * s ^ k) (S := F x s t)
      (b := fun k => M * ε ^ k) (A3' (x, t) hxt s hsρ) hb hbs K
    exact this.trans (chargeGeom_tail hε0 hε hM0x K)
  -- Term 2: the Taylor expansion in `t` of each coefficient.
  have T2 : ∀ k ∈ Finset.range K,
      ‖s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l)‖ ≤
        2 * M * ε ^ k * τ ^ (K - k) := by
    intro k _
    have hb : ∀ l, ‖chargeTaylorCoeff F k l x * t ^ l‖ ≤ (M / ρ ^ k) * τ ^ l := by
      intro l
      rw [norm_mul, norm_pow]
      calc ‖chargeTaylorCoeff F k l x‖ * ‖t‖ ^ l ≤ (M / ρ ^ k / ρ ^ l) * ‖t‖ ^ l :=
            mul_le_mul_of_nonneg_right (hd2 k l x hx) (by positivity)
        _ = (M / ρ ^ k) * τ ^ l := by rw [hτdef, div_pow]; ring
    have hbs : Summable (fun l : ℕ => (M / ρ ^ k) * τ ^ l) :=
      (summable_geometric_of_lt_one hτ0 (by linarith)).mul_left (M / ρ ^ k)
    have hT := chargeTaylor_tail (f := fun l => chargeTaylorCoeff F k l x * t ^ l) (S := a k (x, t))
      (b := fun l => (M / ρ ^ k) * τ ^ l) (hd3 k x hx t htρ) hb hbs (K - k)
    have hgeom := chargeGeom_tail hτ0 hτ (div_nonneg hM0x (pow_nonneg hρ.le k)) (K - k)
    have hnorm : ‖s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l)‖ =
        ‖s‖ ^ k * ‖a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l‖ := by
      rw [norm_mul, norm_pow]
    rw [hnorm]
    calc ‖s‖ ^ k * ‖a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l‖
        ≤ ‖s‖ ^ k * (2 * (M / ρ ^ k) * τ ^ (K - k)) :=
          mul_le_mul_of_nonneg_left (hT.trans hgeom) (by positivity)
      _ = 2 * M * ε ^ k * τ ^ (K - k) := by rw [hεdef, div_pow]; ring
  -- Splitting the error into the two terms.
  have hid : F x s t - ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * s ^ k * t ^ l =
      (F x s t - ∑ k ∈ Finset.range K, a k (x, t) * s ^ k) +
        ∑ k ∈ Finset.range K, s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l) := by
    have hsum : ∑ k ∈ Finset.range K, s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l)
        = ∑ k ∈ Finset.range K, a k (x, t) * s ^ k -
          ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * s ^ k * t ^ l := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro l _
        ring
    rw [hsum]; ring
  have hθK : ε ^ K ≤ θ ^ K := pow_le_pow_left₀ hε0 hεθ K
  have hterm2 : ∀ k ∈ Finset.range K, ‖s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l)‖ ≤ 2 * M * θ ^ K := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_range.mp hk).le
    refine (T2 k hk).trans ?_
    have hprod : ε ^ k * τ ^ (K - k) ≤ θ ^ K := by
      calc ε ^ k * τ ^ (K - k) ≤ θ ^ k * θ ^ (K - k) :=
            mul_le_mul (pow_le_pow_left₀ hε0 hεθ k) (pow_le_pow_left₀ hτ0 hτθ _)
              (pow_nonneg hτ0 _) (pow_nonneg hθ0 _)
        _ = θ ^ K := by rw [← pow_add, Nat.add_sub_cancel' hkK]
    calc 2 * M * ε ^ k * τ ^ (K - k) = 2 * M * (ε ^ k * τ ^ (K - k)) := by ring
      _ ≤ 2 * M * θ ^ K := mul_le_mul_of_nonneg_left hprod (by positivity)
  rw [hθdef] at hterm2 ⊢
  rw [hid]
  calc ‖(F x s t - ∑ k ∈ Finset.range K, a k (x, t) * s ^ k) +
        ∑ k ∈ Finset.range K, s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l)‖
      ≤ ‖F x s t - ∑ k ∈ Finset.range K, a k (x, t) * s ^ k‖ +
          ‖∑ k ∈ Finset.range K, s ^ k * (a k (x, t) - ∑ l ∈ Finset.range (K - k), chargeTaylorCoeff F k l x * t ^ l)‖ :=
        norm_add_le _ _
    _ ≤ 2 * M * ε ^ K + ∑ k ∈ Finset.range K, 2 * M * θ ^ K :=
        add_le_add T1 ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm2))
    _ ≤ 2 * M * θ ^ K + ∑ k ∈ Finset.range K, 2 * M * θ ^ K := by
        have : 2 * M * ε ^ K ≤ 2 * M * θ ^ K := mul_le_mul_of_nonneg_left hθK (by positivity)
        linarith
    _ = 2 * ((K : ℝ) + 1) * M * θ ^ K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The five analytic arguments as a function of the inner clock `q` and of the two variables
`s = Q^{-1/d}`, `t = Q^{-1/d} log Q` (see `chargeArguments`). -/
private noncomputable def chargeZeta (d : ℕ) (q s t : ℂ) : Fin 5 → ℂ :=
  ![chargePower d 1 q * s, chargePower d 1 q * (t - s * Complex.log q), t, s * Complex.log q,
    chargePower d (-1) q * Complex.log q]

private theorem chargeArguments_eq_zeta (d : ℕ) (q Q : ℂ) :
    chargeArguments d q Q = chargeZeta d q (chargePower d (-1) Q)
      (chargePower d (-1) Q * Complex.log Q) := by
  funext i
  fin_cases i <;> simp [chargeArguments, chargeZeta] <;> ring

private theorem chargePower_neg_pow (d : ℕ) (hd : 0 < d) (Q : ℂ) (j : ℕ) :
    chargePower d (-1) Q ^ (d * j) = Q⁻¹ ^ j := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold chargePower
  rw [← Complex.cpow_nat_mul]
  have h : ((d * j : ℕ) : ℂ) * (((-1 : ℤ) : ℂ) / (d : ℂ)) = -(j : ℂ) := by
    push_cast; field_simp
  rw [h, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

private theorem norm_chargePower_neg (d : ℕ) (Q : ℂ) :
    ‖chargePower d (-1) Q‖ = ‖Q‖ ^ (-(1 : ℝ) / d) := by
  have h : chargePower d (-1) Q = Q ^ (((-(1 : ℝ) / d : ℝ)) : ℂ) := by
    unfold chargePower; congr 1; push_cast; ring
  rw [h, Complex.norm_cpow_real]

private theorem norm_chargePower_pos (d : ℕ) (q : ℂ) :
    ‖chargePower d 1 q‖ = ‖q‖ ^ ((1 : ℝ) / d) := by
  have h : chargePower d 1 q = q ^ (((1 : ℝ) / d : ℝ) : ℂ) := by
    unfold chargePower; congr 1; push_cast; ring
  rw [h, Complex.norm_cpow_real]

private theorem norm_complex_log_le (z : ℂ) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  linarith [Complex.abs_arg_le_pi z]

private theorem norm_chargePower_neg_mul_log_le (d : ℕ) (hd : 0 < d) (q : ℂ) (hq : 1 ≤ ‖q‖) :
    ‖chargePower d (-1) q * Complex.log q‖ ≤ d + Real.pi := by
  have hL0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < ‖q‖ := by linarith
  have hn : ‖chargePower d (-1) q‖ = Real.exp (-(Real.log ‖q‖ / d)) := by
    rw [norm_chargePower_neg, Real.rpow_def_of_pos hq0]
    congr 1; ring
  have hdiv0 : 0 ≤ Real.log ‖q‖ / d := div_nonneg hL0 hd'.le
  have hu0 : 0 ≤ Real.exp (-(Real.log ‖q‖ / d)) := (Real.exp_pos _).le
  have hu1 : Real.exp (-(Real.log ‖q‖ / d)) * (1 + Real.log ‖q‖ / d) ≤ 1 := by
    have h1 : Real.exp (Real.log ‖q‖ / d) * Real.exp (-(Real.log ‖q‖ / d)) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : 1 + Real.log ‖q‖ / d ≤ Real.exp (Real.log ‖q‖ / d) := by
      linarith [Real.add_one_le_exp (Real.log ‖q‖ / d)]
    nlinarith [Real.exp_pos (-(Real.log ‖q‖ / d))]
  have hlog : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
    refine (norm_complex_log_le q).trans ?_
    rw [abs_of_nonneg hL0]
  have hLd : Real.exp (-(Real.log ‖q‖ / d)) * (Real.log ‖q‖ / d) ≤ 1 := by
    have e : Real.exp (-(Real.log ‖q‖ / d)) * (Real.log ‖q‖ / d) =
        Real.exp (-(Real.log ‖q‖ / d)) * (1 + Real.log ‖q‖ / d) -
          Real.exp (-(Real.log ‖q‖ / d)) := by ring
    linarith
  have hL' : Real.exp (-(Real.log ‖q‖ / d)) * Real.log ‖q‖ ≤ d := by
    have e : Real.exp (-(Real.log ‖q‖ / d)) * Real.log ‖q‖ =
        (d : ℝ) * (Real.exp (-(Real.log ‖q‖ / d)) * (Real.log ‖q‖ / d)) := by
      field_simp
    rw [e]
    nlinarith
  have hu_le : Real.exp (-(Real.log ‖q‖ / d)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  rw [norm_mul, hn]
  calc Real.exp (-(Real.log ‖q‖ / d)) * ‖Complex.log q‖
      ≤ Real.exp (-(Real.log ‖q‖ / d)) * (Real.log ‖q‖ + Real.pi) :=
        mul_le_mul_of_nonneg_left hlog hu0
    _ = Real.exp (-(Real.log ‖q‖ / d)) * Real.log ‖q‖ +
          Real.exp (-(Real.log ‖q‖ / d)) * Real.pi := by ring
    _ ≤ d + Real.pi := by nlinarith [Real.pi_pos]

/-- The small-argument domain of the profile functions: the ball of radius `r` with the first
profile ratio in the unit disc. -/
private def chargeZ (r : ℝ) : Set (Fin 5 → ℂ) := {ζ | ‖ζ‖ < r ∧ ‖ζ 0‖ < 1}

private theorem chargeZeta_comp_le (d : ℕ) {B0 σ : ℝ} (hB0 : 1 ≤ B0) (hσ : 0 ≤ σ) (q s t : ℂ)
    (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B0) (hs : ‖s‖ ≤ σ) (ht : ‖t‖ ≤ σ) :
    ‖chargeZeta d q s t 0‖ ≤ σ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ∧
    ‖chargeZeta d q s t 1‖ ≤ σ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ∧
    ‖chargeZeta d q s t 2‖ ≤ σ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ∧
    ‖chargeZeta d q s t 3‖ ≤ σ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) := by
  have hpi0 := Real.pi_pos
  have hlogB : 0 ≤ Real.log B0 := Real.log_nonneg hB0
  have hΛ0 : 0 ≤ Real.log B0 + Real.pi := by linarith
  have hlogq : ‖Complex.log q‖ ≤ Real.log B0 + Real.pi := by
    refine (norm_complex_log_le q).trans ?_
    rw [abs_of_nonneg (Real.log_nonneg hq1)]
    have := Real.log_le_log (by linarith) hqB
    linarith
  have hM : 0 ≤ B0 ^ ((1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
  have hqpow : ‖chargePower d 1 q‖ ≤ B0 ^ ((1 : ℝ) / d) := by
    rw [norm_chargePower_pos]
    exact Real.rpow_le_rpow (by linarith) hqB (by positivity)
  have hKpos : 1 ≤ (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) := by
    have h1 : 1 ≤ 1 + B0 ^ ((1 : ℝ) / d) := by linarith
    have h2 : 1 ≤ 1 + (Real.log B0 + Real.pi) := by linarith
    nlinarith
  have hKM : B0 ^ ((1 : ℝ) / d) ≤ (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) := by
    nlinarith
  have hKΛ : Real.log B0 + Real.pi ≤ (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) := by
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ‖chargePower d 1 q * s‖ ≤ _
    rw [norm_mul]
    nlinarith [norm_nonneg s, norm_nonneg (chargePower d 1 q)]
  · show ‖chargePower d 1 q * (t - s * Complex.log q)‖ ≤ _
    rw [norm_mul]
    have hin : ‖t - s * Complex.log q‖ ≤ σ + σ * (Real.log B0 + Real.pi) := by
      calc ‖t - s * Complex.log q‖ ≤ ‖t‖ + ‖s‖ * ‖Complex.log q‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ σ + σ * (Real.log B0 + Real.pi) :=
            add_le_add ht (mul_le_mul hs hlogq (norm_nonneg _) hσ)
    have h1 : ‖chargePower d 1 q‖ * ‖t - s * Complex.log q‖ ≤
        B0 ^ ((1 : ℝ) / d) * (σ + σ * (Real.log B0 + Real.pi)) :=
      mul_le_mul hqpow hin (norm_nonneg _) hM
    nlinarith
  · show ‖t‖ ≤ _
    nlinarith [norm_nonneg t]
  · show ‖s * Complex.log q‖ ≤ _
    rw [norm_mul]
    nlinarith [norm_nonneg s, norm_nonneg (Complex.log q)]

private theorem chargeZeta_mem (d : ℕ) (hd : 0 < d) {B0 r σ : ℝ}
    (hr : 16 * (d : ℝ) + 32 ≤ r) (hB0 : 1 ≤ B0) (hσ : 0 ≤ σ) (q s t : ℂ)
    (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B0) (hs : ‖s‖ ≤ σ) (ht : ‖t‖ ≤ σ)
    (hK : σ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ≤ 1 / 2) :
    chargeZeta d q s t ∈ chargeZ r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi := Real.pi_le_four
  obtain ⟨h0, h1, h2, h3⟩ := chargeZeta_comp_le d hB0 hσ q s t hq1 hqB hs ht
  have hr0 : 0 < r := by nlinarith
  have hdr : (d : ℝ) + Real.pi < r := by nlinarith
  refine ⟨?_, by linarith⟩
  rw [pi_norm_lt_iff hr0]
  intro i
  fin_cases i
  · show ‖chargeZeta d q s t 0‖ < r
    linarith
  · show ‖chargeZeta d q s t 1‖ < r
    linarith
  · show ‖chargeZeta d q s t 2‖ < r
    linarith
  · show ‖chargeZeta d q s t 3‖ < r
    linarith
  · show ‖chargePower d (-1) q * Complex.log q‖ < r
    have := norm_chargePower_neg_mul_log_le d hd q hq1
    linarith

private theorem charge_decay (d : ℕ) (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ Q : ℂ, T < ‖Q‖ →
      ‖chargePower d (-1) Q‖ ≤ σ ∧ ‖chargePower d (-1) Q‖ * (|Real.log ‖Q‖| + Real.pi) ≤ σ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi0 := Real.pi_pos
  set c : ℝ := (2 * (d : ℝ) + Real.pi) / σ with hc
  have hc0 : 0 < c := by positivity
  have hσc : σ * c = 2 * (d : ℝ) + Real.pi := by rw [hc]; field_simp
  refine ⟨max 1 ((c + 1) ^ (2 * d)), le_max_left _ _, fun Q hQ => ?_⟩
  have hx1 : 1 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ
  have hxc : (c + 1) ^ (2 * d) < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖Q‖ ^ ((1 : ℝ) / (2 * d)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow hx1.le (by positivity)
  have hux : u ^ (2 * d) = ‖Q‖ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have e : (1 : ℝ) / (2 * d) * ((2 * d : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [e, Real.rpow_one]
  have hux' : ‖Q‖ = u ^ (((2 * d : ℕ)) : ℝ) := by rw [Real.rpow_natCast, hux]
  have hcu : c < u := by
    have h1 : (c + 1) ^ (2 * d) < u ^ (2 * d) := by rw [hux]; exact hxc
    have h2 := lt_of_pow_lt_pow_left₀ (2 * d) hu0.le h1
    linarith
  have hX : ‖chargePower d (-1) Q‖ = (u ^ 2)⁻¹ := by
    rw [norm_chargePower_neg, hux', ← Real.rpow_mul hu0.le]
    rw [show ((2 * d : ℕ) : ℝ) * (-(1 : ℝ) / d) = -(2 : ℝ) by push_cast; field_simp]
    rw [Real.rpow_neg hu0.le, Real.rpow_two]
  have hlog : Real.log ‖Q‖ ≤ 2 * d * u := by
    have h := Real.log_le_rpow_div (x := ‖Q‖) (ε := (1 : ℝ) / (2 * d)) (by linarith)
      (by positivity)
    have e : ‖Q‖ ^ ((1 : ℝ) / (2 * d)) / ((1 : ℝ) / (2 * d)) = 2 * d * u := by
      rw [← hu]; field_simp
    linarith
  have hu_inv : u⁻¹ ≤ σ := by
    rw [inv_le_comm₀ hu0 hσ]
    have h1 : 1 ≤ σ * c := by rw [hσc]; linarith
    have : σ⁻¹ ≤ c := by
      calc σ⁻¹ = σ⁻¹ * 1 := (mul_one _).symm
        _ ≤ σ⁻¹ * (σ * c) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c := by field_simp
    linarith
  have hAbs : |Real.log ‖Q‖| = Real.log ‖Q‖ := abs_of_nonneg (Real.log_nonneg hx1.le)
  refine ⟨?_, ?_⟩
  · rw [hX]
    calc (u ^ 2)⁻¹ ≤ u⁻¹ := by
          apply inv_anti₀ hu0
          nlinarith
      _ ≤ σ := hu_inv
  · rw [hX, hAbs]
    have h1 : (u ^ 2)⁻¹ * (Real.log ‖Q‖ + Real.pi) ≤ (u ^ 2)⁻¹ * (2 * d * u + Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (u ^ 2)⁻¹ * (2 * d * u + Real.pi) = 2 * d * u⁻¹ + (u ^ 2)⁻¹ * Real.pi := by
      field_simp
    have h3 : (u ^ 2)⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 (by nlinarith)
    have h4 : (u ^ 2)⁻¹ * Real.pi ≤ u⁻¹ * Real.pi :=
      mul_le_mul_of_nonneg_right h3 hpi0.le
    have h5 : 2 * d * u⁻¹ + u⁻¹ * Real.pi = (2 * d + Real.pi) * u⁻¹ := by ring
    have h6 : (2 * d + Real.pi) * u⁻¹ < σ := by
      have e1 : (2 * d + Real.pi) * u⁻¹ = σ * c * u⁻¹ := by rw [hσc]
      have e2 : σ * c * u⁻¹ < σ * u * u⁻¹ := by
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hu0)
        exact mul_lt_mul_of_pos_left hcu hσ
      have e3 : σ * u * u⁻¹ = σ := by field_simp
      linarith
    linarith

private theorem chargeArguments_mem (d : ℕ) (hd : 0 < d) {B0 r σ T : ℝ}
    (hr : 16 * (d : ℝ) + 32 ≤ r) (hB0 : 1 ≤ B0) (hσ : 0 < σ)
    (hK : σ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ≤ 1 / 2)
    (hT : ∀ Q : ℂ, T < ‖Q‖ → ‖chargePower d (-1) Q‖ ≤ σ ∧
      ‖chargePower d (-1) Q‖ * (|Real.log ‖Q‖| + Real.pi) ≤ σ)
    (q Q : ℂ) (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B0) (hQ : T < ‖Q‖) :
    chargeArguments d q Q ∈ chargeZ r := by
  rw [chargeArguments_eq_zeta]
  obtain ⟨hX, hY⟩ := hT Q hQ
  refine chargeZeta_mem d hd hr hB0 hσ.le q _ _ hq1 hqB hX ?_ hK
  rw [norm_mul]
  calc ‖chargePower d (-1) Q‖ * ‖Complex.log Q‖
      ≤ ‖chargePower d (-1) Q‖ * (|Real.log ‖Q‖| + Real.pi) :=
        mul_le_mul_of_nonneg_left (norm_complex_log_le Q) (norm_nonneg _)
    _ ≤ σ := hY

private theorem chargeZeta_analyticAt (d : ℕ) {q : ℂ} (hq : 0 < q.re) (s t : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => chargeZeta d p.1 p.2.1 p.2.2) (q, s, t) := by
  have hslit : q ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hq)
  have hpow : ∀ c : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1 ^ c) (q, s, t) := fun c =>
    AnalyticAt.cpow analyticAt_fst analyticAt_const (by simpa using hslit)
  have hlog : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Complex.log p.1) (q, s, t) :=
    AnalyticAt.clog analyticAt_fst (by simpa using hslit)
  have hS : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) (q, s, t) :=
    AnalyticAt.comp (g := fun z : ℂ × ℂ => z.1) (f := fun p : ℂ × ℂ × ℂ => p.2)
      analyticAt_fst analyticAt_snd
  have hT : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) (q, s, t) :=
    AnalyticAt.comp (g := fun z : ℂ × ℂ => z.2) (f := fun p : ℂ × ℂ × ℂ => p.2)
      analyticAt_snd analyticAt_snd
  have hpowq : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => chargePower d 1 p.1) (q, s, t) := by
    unfold chargePower; exact hpow _
  have hpowQ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => chargePower d (-1) p.1) (q, s, t) := by
    unfold chargePower; exact hpow _
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simp only [chargeZeta]
    exact hpowq.mul hS
  · simp only [chargeZeta]
    exact hpowq.mul (hT.sub (hS.mul hlog))
  · simp only [chargeZeta]
    exact hT
  · simp only [chargeZeta]
    exact hS.mul hlog
  · simp only [chargeZeta]
    exact hpowQ.mul hlog

private theorem additiveInnerRoom_isOpen (threshold angle : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom threshold angle upper) := by
  unfold additiveInnerRoom
  refine IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re) ?_
  cases upper
  · exact isOpen_lt (f := fun q : ℂ => -(angle * q.re)) (g := fun q : ℂ => -q.im)
      (by fun_prop) (by fun_prop)
  · exact isOpen_lt (f := fun q : ℂ => -(angle * q.re)) (g := fun q : ℂ => q.im)
      (by fun_prop) (by fun_prop)

private theorem chargeZeta_taylor_analytic (d : ℕ) (hd : 0 < d) {θ₀ α₀ r ρ B0 : ℝ}
    {upper : Bool} {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀) (hB0 : 1 ≤ B0) (hρ : 0 < ρ)
    (hr : 16 * (d : ℝ) + 32 ≤ r)
    (hK : ρ * ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ≤ 1 / 2)
    (g : ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (hg : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => g p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room}) :
    AnalyticOnNhd ℂ
      (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ => g p.1.1.1 (chargeZeta d p.1.1.1 p.2 p.1.2) p.1.1.2)
      ((({x : ℂ × ComplexSpace a | x.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖x.1‖ < B0 ∧ x.2 ∈ room}
        ×ˢ Metric.ball (0 : ℂ) ρ) ×ˢ Metric.ball (0 : ℂ) ρ)) := by
  set D := (({x : ℂ × ComplexSpace a | x.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖x.1‖ < B0 ∧ x.2 ∈ room}
        ×ˢ Metric.ball (0 : ℂ) ρ) ×ˢ Metric.ball (0 : ℂ) ρ) with hD
  have hq_props : ∀ q : ℂ, q ∈ additiveInnerRoom θ₀ α₀ upper → 0 < q.re ∧ 1 ≤ ‖q‖ := by
    intro q hq
    have h1 : θ₀ < q.re := hq.1
    have h2 : q.re ≤ ‖q‖ := Complex.re_le_norm q
    exact ⟨by linarith, by linarith⟩
  have hΦmaps : Set.MapsTo
      (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ =>
        ((p.1.1.1, chargeZeta d p.1.1.1 p.2 p.1.2, p.1.1.2) : ℂ × (Fin 5 → ℂ) × ComplexSpace a))
      D {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧
        p.2.2 ∈ room} := by
    rintro p ⟨⟨⟨hq, hqB, hw⟩, ht⟩, hs⟩
    obtain ⟨_, hq1⟩ := hq_props _ hq
    refine ⟨hq, ?_, hw⟩
    rw [Metric.mem_ball, dist_zero_right] at hs ht
    exact chargeZeta_mem d hd hr hB0 hρ.le p.1.1.1 p.2 p.1.2 hq1 hqB.le hs.le ht.le hK
  have hΦan : AnalyticOnNhd ℂ (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ =>
      ((p.1.1.1, chargeZeta d p.1.1.1 p.2 p.1.2, p.1.1.2) : ℂ × (Fin 5 → ℂ) × ComplexSpace a)) D := by
    intro p hp
    obtain ⟨⟨⟨hq, _, _⟩, _⟩, _⟩ := hp
    have hq0 : 0 < p.1.1.1.re := (hq_props _ hq).1
    have hf1 : AnalyticAt ℂ (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ => p.1.1.1) p :=
      analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
    have hf3 : AnalyticAt ℂ (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ => p.1.1.2) p :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
    have hmap : AnalyticAt ℂ (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ =>
        ((p.1.1.1, p.2, p.1.2) : ℂ × ℂ × ℂ)) p :=
      AnalyticAt.prod hf1 (AnalyticAt.prod analyticAt_snd (analyticAt_snd.comp analyticAt_fst))
    have hz : AnalyticAt ℂ (fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ =>
        chargeZeta d p.1.1.1 p.2 p.1.2) p :=
      AnalyticAt.comp (g := fun z : ℂ × ℂ × ℂ => chargeZeta d z.1 z.2.1 z.2.2)
        (f := fun p : ((ℂ × ComplexSpace a) × ℂ) × ℂ => ((p.1.1.1, p.2, p.1.2) : ℂ × ℂ × ℂ))
        (x := p) (chargeZeta_analyticAt d hq0 p.2 p.1.2) hmap
    exact AnalyticAt.prod hf1 (AnalyticAt.prod hz hf3)
  exact hg.comp hΦan hΦmaps

/-- A sequence whose consecutive ratios are at most one half has partial sums at most twice its
first term. -/
private theorem chargeGeom_sum_le {t : ℕ → ℝ} (J : ℕ) (h0 : 0 ≤ t 0)
    (hstep : ∀ j, j + 1 < J → t (j + 1) ≤ t j / 2) :
    ∑ j ∈ Finset.range J, t j ≤ 2 * t 0 := by
  have hbound : ∀ j, j < J → t j ≤ t 0 * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k hk
      calc t (k + 1) ≤ t k / 2 := h2
        _ ≤ t 0 * (1 / 2) ^ k / 2 := by linarith
        _ = t 0 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  calc ∑ j ∈ Finset.range J, t j ≤ ∑ j ∈ Finset.range J, t 0 * (1 / 2) ^ j :=
        Finset.sum_le_sum fun j hj => hbound j (Finset.mem_range.mp hj)
    _ = t 0 * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ t 0 * 2 := mul_le_mul_of_nonneg_left (by
          have := sum_geometric_two_le J
          simpa using this) h0
    _ = 2 * t 0 := by ring

/-- Polynomial times exponential decay eventually stays below one. -/
private theorem chargeExpDecay_le_one (s b : ℝ) (hb : 0 < b) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → x ^ s * Real.exp (-b * x) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h).2 1 one_pos)
  refine ⟨max 1 T, le_max_left _ _, fun x hx => ?_⟩
  exact (hT x ((le_max_right _ _).trans hx)).le

private theorem chargePower_neg_one_pow (d : ℕ) (hd : 0 < d) (Q : ℂ) (n : ℕ) :
    chargePower d (-1) Q ^ n = chargePower d (-(n : ℤ)) Q := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold chargePower
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

private theorem chargePower_mul_chargePower (d : ℕ) {Q : ℂ} (hQ : Q ≠ 0) (β m : ℤ) :
    chargePower d β Q * chargePower d m Q = chargePower d (β + m) Q := by
  unfold chargePower
  rw [← Complex.cpow_add _ _ hQ]
  congr 1
  push_cast
  ring

/-- Regrouping of a bounded monomial: `Q^{β/d} (log Q)^f X^I (X log Q)^k` equals the monomial with
prefactor `Q^{(β-a-b)/d} (log Q)^{f+b}` and degrees `(I-a, k-b)`, where `a ≤ I`, `b ≤ k`. -/
private theorem chargeMonomial_regroup (d : ℕ) (hd : 0 < d) {Q : ℂ} (hQ : Q ≠ 0) (β : ℤ)
    (f I k a b : ℕ) (ha : a ≤ I) (hb : b ≤ k) :
    chargePower d β Q * Complex.log Q ^ f *
        (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k) =
      chargePower d (β - (a : ℤ) - (b : ℤ)) Q * Complex.log Q ^ (f + b) *
        (chargePower d (-1) Q ^ (I - a) * (chargePower d (-1) Q * Complex.log Q) ^ (k - b)) := by
  obtain ⟨a', rfl⟩ : ∃ a', I = a + a' := ⟨I - a, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', k = b + b' := ⟨k - b, by omega⟩
  rw [show a + a' - a = a' by omega, show b + b' - b = b' by omega]
  have hQpart : chargePower d β Q * chargePower d (-((a + a' : ℕ) : ℤ)) Q *
      chargePower d (-((b + b' : ℕ) : ℤ)) Q =
      chargePower d (β - (a : ℤ) - (b : ℤ)) Q * chargePower d (-(a' : ℤ)) Q *
        chargePower d (-(b' : ℤ)) Q := by
    rw [chargePower_mul_chargePower d hQ, chargePower_mul_chargePower d hQ,
      chargePower_mul_chargePower d hQ, chargePower_mul_chargePower d hQ]
    congr 1
    push_cast
    ring
  have hL : Complex.log Q ^ f * Complex.log Q ^ (b + b') =
      Complex.log Q ^ (f + b) * Complex.log Q ^ b' := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  simp only [mul_pow, chargePower_neg_one_pow d hd]
  calc _ = (chargePower d β Q * chargePower d (-((a + a' : ℕ) : ℤ)) Q *
        chargePower d (-((b + b' : ℕ) : ℤ)) Q) * (Complex.log Q ^ f * Complex.log Q ^ (b + b')) := by
          ring
    _ = (chargePower d (β - (a : ℤ) - (b : ℤ)) Q * chargePower d (-(a' : ℤ)) Q *
        chargePower d (-(b' : ℤ)) Q) * (Complex.log Q ^ (f + b) * Complex.log Q ^ b') := by
          rw [hQpart, hL]
    _ = _ := by ring

/-- The shift `M₀ = max 0 β + d (f + 1)` of a fringe prefactor `π = (α, β, e, f)`. -/
private def chargeShift (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) : ℕ :=
  (max 0 π.2.1).toNat + d * (π.2.2.2 + 1)

/-- The image of a fringe monomial `(π, I, k)` in the bounded indexing: with `a = min I M₀` and
`b = min k M₀`, the prefactor `(β - a - b, f + b)` and the degrees `(I - a, k - b)`. -/
private def chargeRegroup (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ) : (ℤ × ℕ) × (Fin 2 → ℕ) :=
  ((π.2.1 - ((min I (chargeShift d π) : ℕ) : ℤ) - ((min k (chargeShift d π) : ℕ) : ℤ),
      π.2.2.2 + min k (chargeShift d π)),
    ![I - min I (chargeShift d π), k - min k (chargeShift d π)])

/-- The fringe monomial of `π` at `X^I (X log Q)^k` equals the bounded monomial of its image. -/
private theorem chargeRegroup_monomial (d : ℕ) (hd : 0 < d) {Q : ℂ} (hQ : Q ≠ 0)
    (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ) :
    chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
        (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k) =
      chargeBoundedPrefactor d (chargeRegroup d π I k).1 Q *
        (chargePower d (-1) Q ^ (chargeRegroup d π I k).2 0 *
          (chargePower d (-1) Q * Complex.log Q) ^ (chargeRegroup d π I k).2 1) := by
  have ha : min I (chargeShift d π) ≤ I := min_le_left _ _
  have hb : min k (chargeShift d π) ≤ k := min_le_left _ _
  unfold chargeBoundedPrefactor chargeRegroup
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact chargeMonomial_regroup d hd hQ π.2.1 π.2.2.2 I k _ _ ha hb

/-- The `q`-factor `q^{α/d} (log q)^e` of a fringe prefactor `π = (α, β, e, f)`. -/
private def chargeQFactor (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (q : ℂ) : ℂ :=
  chargePower d π.1 q * Complex.log q ^ π.2.2.1

/-- The order `j` fringe function of one prefactor, in the clock `q`, the arguments `(s, t)` of
`chargeZeta` and the bounded point `w`, with the infinite-anchor replacement `g`. -/
private def chargeTaylorFun (d : ℕ) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ → (Fin 5 → ℂ) →
    ComplexSpace a → ℂ) (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ) :
    ℂ × ComplexSpace a → ℂ → ℂ → ℂ :=
  fun x s t => gn π j x.1 (chargeZeta d x.1 s t) x.2

/-- The coefficient of the monomial `X^I Y^k` of the fringe prefactor `π`, summed over the orders
`j` with `d j ≤ I` (the order `j` contributes `X^{dj}` through `Q^{-j}`). -/
private noncomputable def chargeMomentCoeff (d : ℕ) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ →
    (Fin 5 → ℂ) → ComplexSpace a → ℂ) (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ)
    (x : ℂ × ComplexSpace a) : ℂ :=
  ∑ j ∈ Finset.range (I + 1), if d * j ≤ I then
    chargeTaylorCoeff (chargeTaylorFun d gn π j) (I - d * j) k x else 0

/-- The bounded prefactors: the shifted exponents `(β - a - b, f + b)` for `a, b ≤ M₀`. -/
private def chargeBoundedPrefs (d : ℕ) (P : Finset (ℤ × ℤ × ℕ × ℕ)) : Finset (ℤ × ℕ) :=
  P.biUnion fun π => (Finset.range (chargeShift d π + 1) ×ˢ Finset.range (chargeShift d π + 1)).image
    fun ab => (π.2.1 - (ab.1 : ℤ) - (ab.2 : ℤ), π.2.2.2 + ab.2)

/-- The bounded coefficient of `(π', κ)` before truncation: the sum of the moment coefficients
of the fringe monomials whose image is `(π', κ)`. It does not depend on `N`, `B`, `Q`. -/
private noncomputable def chargeBoundedFormalAux (d : ℕ) (P : Finset (ℤ × ℤ × ℕ × ℕ))
    (m : ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → ℂ × ComplexSpace a → ℂ)
    (π' : ℤ × ℕ) (κ : Fin 2 → ℕ) (x : ℂ × ComplexSpace a) : ℂ :=
  ∑ π ∈ P, ∑ I ∈ Finset.range (κ 0 + chargeShift d π + 1),
    ∑ k ∈ Finset.range (κ 1 + chargeShift d π + 1),
      if chargeRegroup d π I k = (π', κ) then
        chargeQFactor d π x.1 * m π I k x else 0

private theorem vec2_eq_iff (u : Fin 2 → ℕ) (i j : ℕ) :
    (![i, j] = u) ↔ (i = u 0 ∧ j = u 1) := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext t
    fin_cases t
    · simp [h0]
    · simp [h1]

/-- A fringe monomial mapping to `(π', (i, j))` has `I ≤ i + M₀` and `k ≤ j + M₀`. -/
private theorem chargeRegroup_le (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (I k i j : ℕ) (π' : ℤ × ℕ)
    (h : chargeRegroup d π I k = (π', ![i, j])) :
    I ≤ i + chargeShift d π ∧ k ≤ j + chargeShift d π := by
  have h2 := congrArg Prod.snd h
  have h0 : I - min I (chargeShift d π) = i := by
    have := congrFun h2 0
    simpa [chargeRegroup] using this
  have h1 : k - min k (chargeShift d π) = j := by
    have := congrFun h2 1
    simpa [chargeRegroup] using this
  constructor
  · have := min_le_right I (chargeShift d π)
    omega
  · have := min_le_right k (chargeShift d π)
    omega

/-- The range of the bounded index sums: large enough for all fibres with degree below `N`. -/
private def chargeBd (d N : ℕ) (P : Finset (ℤ × ℤ × ℕ × ℕ)) : ℕ :=
  N + P.sup (chargeShift d)

/-- A double sum of a function vanishing outside `[0, a] × [0, b]` can be taken over any box
`[0, M)²` containing it. -/
private theorem sum_box_extend (A : ℕ → ℕ → ℂ) {a b M : ℕ} (ha : a < M) (hb : b < M)
    (hz : ∀ I k, A I k ≠ 0 → I ≤ a ∧ k ≤ b) :
    ∑ I ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1), A I k =
      ∑ I ∈ Finset.range M, ∑ k ∈ Finset.range M, A I k := by
  calc ∑ I ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1), A I k
      = ∑ I ∈ Finset.range (a + 1), ∑ k ∈ Finset.range M, A I k := by
        apply Finset.sum_congr rfl
        intro I _
        apply Finset.sum_subset (Finset.range_mono (show b + 1 ≤ M by omega))
        intro k _ hk
        by_contra hne
        have := (hz I k hne).2
        exact hk (Finset.mem_range.mpr (by omega))
    _ = ∑ I ∈ Finset.range M, ∑ k ∈ Finset.range M, A I k := by
        apply Finset.sum_subset (Finset.range_mono (show a + 1 ≤ M by omega))
        intro I _ hI
        apply Finset.sum_eq_zero
        intro k _
        by_contra hne
        have := (hz I k hne).1
        exact hI (Finset.mem_range.mpr (by omega))

private theorem chargeRegroup_mem (d : ℕ) (P : Finset (ℤ × ℤ × ℕ × ℕ)) {π : ℤ × ℤ × ℕ × ℕ}
    (hπ : π ∈ P) (I k : ℕ) : (chargeRegroup d π I k).1 ∈ chargeBoundedPrefs d P := by
  unfold chargeBoundedPrefs
  refine Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_image.mpr ⟨(min I (chargeShift d π),
    min k (chargeShift d π)), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))

/-- The sum over `i < N`, `j < N - i` as a sum over the full box with the indicator `i + j < N`. -/
private theorem sum_triangle_eq (N : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), f i j =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i + j < N then f i j else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Summing an indicator over the bounded index `(π', (i, j))` picks out the single index
`y = (π', (i, j))`, with `i + j < N`. -/
private theorem chargeBoundedFiber_single (N : ℕ) (B : Finset (ℤ × ℕ)) (y : (ℤ × ℕ) × (Fin 2 → ℕ))
    (hy : y.1 ∈ B) (T : ℂ) :
    ∑ π' ∈ B, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (if i + j < N then (if y = (π', ![i, j]) then T else 0) else 0) =
      if y.2 0 + y.2 1 < N then T else 0 := by
  have hyv : ∀ π' i j, y = (π', ![i, j]) ↔ (π' = y.1 ∧ i = y.2 0 ∧ j = y.2 1) := by
    intro π' i j
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h1.symm, ?_, ?_⟩
      · have := congrFun h2 0
        simpa using this.symm
      · have := congrFun h2 1
        simpa using this.symm
    · rintro ⟨h1, h2, h3⟩
      apply Prod.ext h1.symm
      funext t
      fin_cases t
      · simp [h2]
      · simp [h3]
  rw [Finset.sum_eq_single y.1
    (fun b _ hb => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      simp [hyv, hb])
    (fun h => absurd hy h)]
  rw [Finset.sum_eq_single (y.2 0)
    (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hyv, hi])
    (fun h => Finset.sum_eq_zero fun j _ => by
      have h' : ¬ (y.2 0 < N) := fun h2 => h (Finset.mem_range.mpr h2)
      have : ¬ (y.2 0 + j < N) := by omega
      simp [this])]
  rw [Finset.sum_eq_single (y.2 1)
    (fun j _ hj => by simp [hyv, hj])
    (fun h => by
      have h' : ¬ (y.2 1 < N) := fun h2 => h (Finset.mem_range.mpr h2)
      by_cases hN : y.2 0 + y.2 1 < N
      · omega
      · simp [hN])]
  by_cases hN : y.2 0 + y.2 1 < N
  · simp [hyv, hN]
  · simp [hN]

/-- One bounded coefficient times its monomial, expanded over the fringe monomials `(π, I, k)`
whose image is `(π', (i, j))`. -/
private theorem chargeBoundedFormal_expand (d : ℕ) (hd : 0 < d) {Q : ℂ} (hQ : Q ≠ 0) (N : ℕ)
    (P : Finset (ℤ × ℤ × ℕ × ℕ))
    (m : ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → ℂ × ComplexSpace a → ℂ)
    (q : ℂ) (w : ComplexSpace a) (π' : ℤ × ℕ) (i j : ℕ) (hij : i + j < N) :
    chargeBoundedPrefactor d π' Q *
        (chargeBoundedFormalAux d P m π' ![i, j] (q, w) *
          chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) =
      ∑ π ∈ P, ∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
        if chargeRegroup d π I k = (π', ![i, j]) then
          chargeQFactor d π q * m π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0 := by
  unfold chargeBoundedFormalAux
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Finset.sum_congr rfl
  intro π hπ
  have hM : chargeShift d π ≤ P.sup (chargeShift d) := Finset.le_sup (f := chargeShift d) hπ
  have hbd : i + chargeShift d π < chargeBd d N P := by
    unfold chargeBd; omega
  have hbd' : j + chargeShift d π < chargeBd d N P := by
    unfold chargeBd; omega
  set A : ℕ → ℕ → ℂ := fun I k => chargeBoundedPrefactor d π' Q *
    ((if chargeRegroup d π I k = (π', ![i, j]) then
        chargeQFactor d π q * m π I k (q, w) else 0) *
      chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) with hA
  have hz : ∀ I k, A I k ≠ 0 → I ≤ i + chargeShift d π ∧ k ≤ j + chargeShift d π := by
    intro I k hne
    have hc : chargeRegroup d π I k = (π', ![i, j]) := by
      by_contra hc
      apply hne
      simp only [hA, if_neg hc, zero_mul, mul_zero]
    exact chargeRegroup_le d π I k i j π' hc
  refine (sum_box_extend A hbd hbd' hz).trans ?_
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : chargeRegroup d π I k = (π', ![i, j])
  · have hmono := chargeRegroup_monomial d hd hQ π I k
    rw [hc] at hmono
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmono
    simp only [hA, if_pos hc]
    linear_combination (-(chargeQFactor d π q * m π I k (q, w))) * hmono
  · simp only [hA, if_neg hc, zero_mul, mul_zero]

private theorem ite_sum_irrel {ι : Type*} (c : Prop) [Decidable c] (s : Finset ι) (f : ι → ℂ) :
    (if c then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if c then f x else 0 := by
  split_ifs <;> simp

/-- The bounded term is the sum over the fringe monomials `(π, I, k)` of those whose image has
degree below `N`: the regrouping does not change the value of the truncated expansion. -/
private theorem chargeBoundedTerm_eq_fringe (d : ℕ) (hd : 0 < d) {Q : ℂ} (hQ : Q ≠ 0) (N : ℕ)
    (P : Finset (ℤ × ℤ × ℕ × ℕ))
    (m : ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → ℂ × ComplexSpace a → ℂ)
    (q : ℂ) (w : ComplexSpace a) :
    chargeBoundedTerm d N (chargeBoundedPrefs d P)
        (fun π' κ q' w' => chargeBoundedFormalAux d P m π' κ (q', w')) q Q w =
      ∑ π ∈ P, ∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
        if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * m π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0 := by
  unfold chargeBoundedTerm
  simp only [Finset.mul_sum]
  -- the triangular index `i + j < N` as a full box
  rw [Finset.sum_congr rfl (fun π' _ => sum_triangle_eq N (fun i j =>
    chargeBoundedPrefactor d π' Q * (chargeBoundedFormalAux d P m π' ![i, j] (q, w) *
      chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j)))]
  -- each coefficient is a sum over the fringe monomials
  have hexp : ∀ π' ∈ chargeBoundedPrefs d P, ∀ i j, i + j < N →
      chargeBoundedPrefactor d π' Q * (chargeBoundedFormalAux d P m π' ![i, j] (q, w) *
          chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) =
        ∑ y ∈ P ×ˢ (Finset.range (chargeBd d N P) ×ˢ Finset.range (chargeBd d N P)),
          if chargeRegroup d y.1 y.2.1 y.2.2 = (π', ![i, j]) then
            chargeQFactor d y.1 q * m y.1 y.2.1 y.2.2 (q, w) *
              (chargePower d y.1.2.1 Q * Complex.log Q ^ y.1.2.2.2 *
                (chargePower d (-1) Q ^ y.2.1 * (chargePower d (-1) Q * Complex.log Q) ^ y.2.2))
          else 0 := by
    intro π' _ i j hij
    rw [chargeBoundedFormal_expand d hd hQ N P m q w π' i j hij]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.sum_product]
  calc _ = ∑ π' ∈ chargeBoundedPrefs d P, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ∑ y ∈ P ×ˢ (Finset.range (chargeBd d N P) ×ˢ Finset.range (chargeBd d N P)),
          (if i + j < N then (if chargeRegroup d y.1 y.2.1 y.2.2 = (π', ![i, j]) then
            chargeQFactor d y.1 q * m y.1 y.2.1 y.2.2 (q, w) *
              (chargePower d y.1.2.1 Q * Complex.log Q ^ y.1.2.2.2 *
                (chargePower d (-1) Q ^ y.2.1 * (chargePower d (-1) Q * Complex.log Q) ^ y.2.2))
            else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro π' hπ'
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i + j < N
        · simp only [if_pos hij]
          exact hexp π' hπ' i j hij
        · simp [hij]
    _ = ∑ x ∈ chargeBoundedPrefs d P ×ˢ (Finset.range N ×ˢ Finset.range N),
          ∑ y ∈ P ×ˢ (Finset.range (chargeBd d N P) ×ˢ Finset.range (chargeBd d N P)),
            (if x.2.1 + x.2.2 < N then (if chargeRegroup d y.1 y.2.1 y.2.2 = (x.1, ![x.2.1, x.2.2])
              then chargeQFactor d y.1 q * m y.1 y.2.1 y.2.2 (q, w) *
                (chargePower d y.1.2.1 Q * Complex.log Q ^ y.1.2.2.2 *
                  (chargePower d (-1) Q ^ y.2.1 * (chargePower d (-1) Q * Complex.log Q) ^ y.2.2))
              else 0) else 0) := by
        simp only [Finset.sum_product]
    _ = ∑ y ∈ P ×ˢ (Finset.range (chargeBd d N P) ×ˢ Finset.range (chargeBd d N P)),
          ∑ x ∈ chargeBoundedPrefs d P ×ˢ (Finset.range N ×ˢ Finset.range N),
            (if x.2.1 + x.2.2 < N then (if chargeRegroup d y.1 y.2.1 y.2.2 = (x.1, ![x.2.1, x.2.2])
              then chargeQFactor d y.1 q * m y.1 y.2.1 y.2.2 (q, w) *
                (chargePower d y.1.2.1 Q * Complex.log Q ^ y.1.2.2.2 *
                  (chargePower d (-1) Q ^ y.2.1 * (chargePower d (-1) Q * Complex.log Q) ^ y.2.2))
              else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ y ∈ P ×ˢ (Finset.range (chargeBd d N P) ×ˢ Finset.range (chargeBd d N P)),
          (if (chargeRegroup d y.1 y.2.1 y.2.2).2 0 + (chargeRegroup d y.1 y.2.1 y.2.2).2 1 < N then
            chargeQFactor d y.1 q * m y.1 y.2.1 y.2.2 (q, w) *
              (chargePower d y.1.2.1 Q * Complex.log Q ^ y.1.2.2.2 *
                (chargePower d (-1) Q ^ y.2.1 * (chargePower d (-1) Q * Complex.log Q) ^ y.2.2))
          else 0) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hyP : y.1 ∈ P := (Finset.mem_product.mp hy).1
        simp only [Finset.sum_product]
        exact chargeBoundedFiber_single N (chargeBoundedPrefs d P)
          (chargeRegroup d y.1 y.2.1 y.2.2) (chargeRegroup_mem d P hyP _ _) _
    _ = _ := by
        simp only [Finset.sum_product]

/-- Reindexing of a tail-shifted sum: `Σ_{I < A} [m ≤ I] g I = Σ_{i < A} [m + i < A] g (m + i)`. -/
private theorem sum_range_ge_reindex (m A : ℕ) (g : ℕ → ℂ) :
    ∑ I ∈ Finset.range A, (if m ≤ I then g I else 0) =
      ∑ i ∈ Finset.range A, (if m + i < A then g (m + i) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (Finset.range A).filter (fun I => m ≤ I) =
      (Finset.range (A - m)).image (fun i => m + i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hmx⟩
      exact ⟨x - m, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have h2 : (Finset.range A).filter (fun i => m + i < A) = Finset.range (A - m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1, h2, Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)]

/-- The moment sum over `(I, k)` equals the sum over the Taylor indices `(j, k, i)` with
`I = d j + i`. -/
private theorem chargeMoment_reindex (d A B : ℕ) (C : ℕ → ℕ → ℕ → ℂ)
    (V : ℕ → ℕ → ℂ) (p : ℕ → ℕ → Prop) [∀ I k, Decidable (p I k)] :
    ∑ I ∈ Finset.range A, ∑ k ∈ Finset.range B, ∑ j ∈ Finset.range A,
        (if d * j ≤ I then (if p I k then V I k * C j (I - d * j) k else 0) else 0) =
      ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range B, ∑ i ∈ Finset.range A,
        (if d * j + i < A then (if p (d * j + i) k then V (d * j + i) k * C j i k else 0)
          else 0) := by
  calc ∑ I ∈ Finset.range A, ∑ k ∈ Finset.range B, ∑ j ∈ Finset.range A,
        (if d * j ≤ I then (if p I k then V I k * C j (I - d * j) k else 0) else 0)
      = ∑ I ∈ Finset.range A, ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range B,
        (if d * j ≤ I then (if p I k then V I k * C j (I - d * j) k else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro I _
        exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range A, ∑ I ∈ Finset.range A, ∑ k ∈ Finset.range B,
        (if d * j ≤ I then (if p I k then V I k * C j (I - d * j) k else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range B, ∑ I ∈ Finset.range A,
        (if d * j ≤ I then (if p I k then V I k * C j (I - d * j) k else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range B, ∑ i ∈ Finset.range A,
        (if d * j + i < A then (if p (d * j + i) k then V (d * j + i) k * C j i k else 0)
          else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        refine (sum_range_ge_reindex (d * j) A
          (fun I => if p I k then V I k * C j (I - d * j) k else 0)).trans ?_
        apply Finset.sum_congr rfl
        intro i _
        simp only [Nat.add_sub_cancel_left]

/-- A sum over `range K` is a sum over `range M` with the indicator `j < K`. -/
private theorem sum_range_lt_indicator (K M : ℕ) (hKM : K ≤ M) (g : ℕ → ℂ) :
    ∑ j ∈ Finset.range K, g j = ∑ j ∈ Finset.range M, if j < K then g j else 0 := by
  rw [← Finset.sum_filter]
  have hs : Finset.range K = (Finset.range M).filter (fun j => j < K) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← hs]

/-- Three-fold version of `sum_range_lt_indicator`, for the index order `(j, i, k)`. -/
private theorem sum_range3_indicator (K M : ℕ) (hKM : K ≤ M) (f : ℕ → ℕ → ℕ → ℂ) :
    ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K, f j i k =
      ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (if j < K then (if i < K then (if k < K then f j i k else 0) else 0) else 0) := by
  simp only [sum_range_lt_indicator K M hKM]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < K
  · simp only [hj, if_true]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i < K
    · simp only [hi, if_true]
    · simp [hi]
  · simp [hj]

/-- Pointwise bookkeeping of the cancellation: a logical identity for the indicators. -/
private theorem ite_tail_pointwise (v : ℂ) (J I' K' S R P : Prop) [Decidable J] [Decidable I']
    [Decidable K'] [Decidable S] [Decidable R] [Decidable P] (hS : S → I' ∧ K')
    (H : R ∧ P → J ∧ S) :
    (if J then (if I' then (if K' then (if S then v else 0) else 0) else 0) else 0) -
        (if R then (if P then v else 0) else 0) =
      if (J ∧ S ∧ ¬ (R ∧ P)) then v else 0 := by
  by_cases hJ : J <;> by_cases hI : I' <;> by_cases hK' : K' <;> by_cases hS' : S <;>
    by_cases hR : R <;> by_cases hP : P <;> simp_all

/-- The truncated fringe sum minus the bounded sum is the sum of the tail terms: those Taylor
indices `(j, i, k)` with `j < K`, `i + k < K` whose image is not in the bounded range. -/
private theorem chargeTrunc_sub_bounded (d K Bd : ℕ) (hKB : K ≤ Bd) (C : ℕ → ℕ → ℕ → ℂ)
    (V : ℕ → ℕ → ℂ) (p : ℕ → ℕ → Prop) [∀ I k, Decidable (p I k)]
    (hK : ∀ j i k, d * j + i < Bd → p (d * j + i) k → j < K ∧ i + k < K) :
    (∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (if i + k < K then V (d * j + i) k * C j i k else 0)) -
      (∑ j ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd, ∑ i ∈ Finset.range Bd,
        (if d * j + i < Bd then (if p (d * j + i) k then V (d * j + i) k * C j i k else 0)
          else 0)) =
      ∑ j ∈ Finset.range Bd, ∑ i ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd,
        (if j < K ∧ i + k < K ∧ ¬ (d * j + i < Bd ∧ p (d * j + i) k) then
          V (d * j + i) k * C j i k else 0) := by
  rw [sum_range3_indicator K Bd hKB]
  have hswap : ∀ j ∈ Finset.range Bd,
      ∑ k ∈ Finset.range Bd, ∑ i ∈ Finset.range Bd,
        (if d * j + i < Bd then (if p (d * j + i) k then V (d * j + i) k * C j i k else 0)
          else 0) =
      ∑ i ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd,
        (if d * j + i < Bd then (if p (d * j + i) k then V (d * j + i) k * C j i k else 0)
          else 0) := fun j _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  exact ite_tail_pointwise _ _ _ _ _ _ _ (fun hS => ⟨by omega, by omega⟩)
    (fun h => hK j i k h.1 h.2)

private theorem norm_chargePower (d : ℕ) (m : ℤ) (Q : ℂ) :
    ‖chargePower d m Q‖ = ‖Q‖ ^ ((m : ℝ) / d) := by
  have h : chargePower d m Q = Q ^ ((((m : ℝ) / d : ℝ)) : ℂ) := by
    unfold chargePower; congr 1; push_cast; ring
  rw [h, Complex.norm_cpow_real]

/-- Polylogarithmic decay: `(1 + log x)^m x^{-δ}` is bounded for `x ≥ 1`. -/
private theorem polylog_decay (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ m * x ^ (-δ) ≤ C := by
  set ε : ℝ := δ / (2 * ((m : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hinv : 0 < 1 / ε := one_div_pos.mpr hε0
  refine ⟨(1 + 1 / ε) ^ m, pow_nonneg (by linarith) m, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε0
  have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx (by positivity)
  have h1 : 1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
    have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
    nlinarith
  have h2 : (1 + Real.log x) ^ m ≤ ((1 + 1 / ε) * x ^ ε) ^ m := by
    apply pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith) h1
  have h3 : ((1 + 1 / ε) * x ^ ε) ^ m = (1 + 1 / ε) ^ m * x ^ (ε * m) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ ε) m, ← Real.rpow_mul hx0.le]
  have h4 : x ^ (ε * m) ≤ x ^ (δ / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hx
    rw [hε]
    have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hpos : 0 < 2 * ((m : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  have h5 : x ^ (-δ) * x ^ (δ / 2) = x ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h6 : x ^ (-(δ / 2)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hx
    linarith
  calc (1 + Real.log x) ^ m * x ^ (-δ)
      ≤ ((1 + 1 / ε) ^ m * x ^ (ε * m)) * x ^ (-δ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← h3]; exact h2
    _ ≤ ((1 + 1 / ε) ^ m * x ^ (δ / 2)) * x ^ (-δ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (1 + 1 / ε) ^ m * (x ^ (-δ) * x ^ (δ / 2)) := by ring
    _ = (1 + 1 / ε) ^ m * x ^ (-(δ / 2)) := by rw [h5]
    _ ≤ (1 + 1 / ε) ^ m * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (1 + 1 / ε) ^ m := mul_one _

/-- The shifted prefactor of a tail monomial has exponent at most `-d (f + 1)`. -/
private theorem chargeRegroup_exponent_le (d : ℕ) (N : ℕ) (hN : 1 ≤ N) (π : ℤ × ℤ × ℕ × ℕ)
    (I k : ℕ) (hdeg : N ≤ (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1) :
    (chargeRegroup d π I k).1.1 ≤ -((d : ℤ) * ((π.2.2.2 : ℤ) + 1)) := by
  have hM0 : ((chargeShift d π : ℕ) : ℤ) = max 0 π.2.1 + (d : ℤ) * ((π.2.2.2 : ℤ) + 1) := by
    unfold chargeShift
    push_cast
    rw [Int.toNat_of_nonneg (le_max_left _ _)]
  have hab : chargeShift d π ≤ min I (chargeShift d π) + min k (chargeShift d π) := by
    by_contra h
    push_neg at h
    have h1 : min I (chargeShift d π) = I := by
      by_contra hI
      have : min I (chargeShift d π) = chargeShift d π := by omega
      omega
    have h2 : min k (chargeShift d π) = k := by
      by_contra hk
      have : min k (chargeShift d π) = chargeShift d π := by omega
      omega
    simp only [chargeRegroup] at hdeg
    rw [h1, h2] at hdeg
    simp at hdeg
    omega
  have hz : ((min I (chargeShift d π) : ℕ) : ℤ) + ((min k (chargeShift d π) : ℕ) : ℤ) ≥
      ((chargeShift d π : ℕ) : ℤ) := by exact_mod_cast hab
  have hle : π.2.1 ≤ max 0 π.2.1 := le_max_right _ _
  simp only [chargeRegroup]
  linarith

private theorem norm_chargePower_neg_pow (d : ℕ) (Q : ℂ) (n : ℕ) :
    ‖chargePower d (-1) Q ^ n‖ = ‖Q‖ ^ (-(n : ℝ) / d) := by
  rw [norm_pow, norm_chargePower_neg, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-- A fringe monomial whose image has degree at least `N` is `O(‖Q‖^{-N/d})`. -/
private theorem chargeTail_norm_le (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 1 ≤ N)
    (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ)
    (hdeg : N ≤ (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℂ, Q ≠ 0 → 1 ≤ ‖Q‖ →
      ‖chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
          (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k)‖ ≤
        C * ‖Q‖ ^ (-(N : ℝ) / d) := by
  have hβ := chargeRegroup_exponent_le d N hN π I k hdeg
  obtain ⟨C0, hC0, hpoly⟩ := polylog_decay
    ((chargeRegroup d π I k).1.2 + (chargeRegroup d π I k).2 1)
    (δ := (π.2.2.2 : ℝ) + 1) (by positivity)
  refine ⟨C0 * (1 + Real.pi) ^ ((chargeRegroup d π I k).1.2 + (chargeRegroup d π I k).2 1),
    by have := Real.pi_pos; positivity, fun Q hQ hQ1 => ?_⟩
  have hx0 : 0 < ‖Q‖ := by linarith
  have hlog0 : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg hQ1
  rw [chargeRegroup_monomial d hd hQ π I k]
  set reg := chargeRegroup d π I k with hreg
  have hpre : ‖chargeBoundedPrefactor d reg.1 Q‖ =
      ‖Q‖ ^ ((reg.1.1 : ℝ) / d) * ‖Complex.log Q‖ ^ reg.1.2 := by
    unfold chargeBoundedPrefactor
    rw [norm_mul, norm_chargePower, norm_pow]
  have e2 : ∀ n : ℕ, ‖(chargePower d (-1) Q * Complex.log Q) ^ n‖ =
      ‖chargePower d (-1) Q ^ n‖ * ‖Complex.log Q‖ ^ n := by
    intro n
    rw [mul_pow, norm_mul, norm_pow, norm_pow]
  have hmono : ‖chargePower d (-1) Q ^ reg.2 0 * (chargePower d (-1) Q * Complex.log Q) ^ reg.2 1‖ =
      ‖Q‖ ^ (-(reg.2 0 : ℝ) / d) * (‖Q‖ ^ (-(reg.2 1 : ℝ) / d) * ‖Complex.log Q‖ ^ reg.2 1) := by
    rw [norm_mul, e2, norm_chargePower_neg_pow, norm_chargePower_neg_pow]
  have hmono' : ‖chargePower d (-1) Q ^ reg.2 0 * (chargePower d (-1) Q * Complex.log Q) ^ reg.2 1‖ =
      ‖Q‖ ^ ((-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d) * ‖Complex.log Q‖ ^ reg.2 1 := by
    rw [hmono, ← mul_assoc, ← Real.rpow_add hx0]
    rw [show -(reg.2 0 : ℝ) / d + -(reg.2 1 : ℝ) / d = (-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d by ring]
  rw [norm_mul, hpre, hmono']
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hβr : (reg.1.1 : ℝ) ≤ -((d : ℝ) * ((π.2.2.2 : ℝ) + 1)) := by exact_mod_cast hβ
  have hdN : (N : ℝ) ≤ (reg.2 0 : ℝ) + (reg.2 1 : ℝ) := by exact_mod_cast hdeg
  have h1 : (reg.1.1 : ℝ) / d ≤ -((π.2.2.2 : ℝ) + 1) := by
    rw [div_le_iff₀ hdr]
    nlinarith
  have h2 : (-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d ≤ -((N : ℝ) / d) := by
    rw [show -((N : ℝ) / d) = -(N : ℝ) / d by ring]
    apply div_le_div_of_nonneg_right _ hdr.le
    linarith
  have hexp : (reg.1.1 : ℝ) / d + (-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d ≤
      -((π.2.2.2 : ℝ) + 1) - (N : ℝ) / d := by
    have h3 : -(N : ℝ) / d = -((N : ℝ) / d) := by ring
    linarith
  have hpow1 : ‖Q‖ ^ ((reg.1.1 : ℝ) / d + (-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d) ≤
      ‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1) - (N : ℝ) / d) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 hexp
  have hsplit : ‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1) - (N : ℝ) / d) =
      ‖Q‖ ^ (-(N : ℝ) / d) * ‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hlogL : ‖Complex.log Q‖ ≤ (1 + Real.pi) * (1 + Real.log ‖Q‖) := by
    refine (norm_complex_log_le Q).trans ?_
    rw [abs_of_nonneg hlog0]
    nlinarith [Real.pi_pos]
  have hLm : ‖Complex.log Q‖ ^ (reg.1.2 + reg.2 1) ≤
      (1 + Real.pi) ^ (reg.1.2 + reg.2 1) * (1 + Real.log ‖Q‖) ^ (reg.1.2 + reg.2 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hlogL _
  have hrearr : ‖Q‖ ^ ((reg.1.1 : ℝ) / d) * ‖Complex.log Q‖ ^ reg.1.2 *
      (‖Q‖ ^ ((-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d) * ‖Complex.log Q‖ ^ reg.2 1) =
      ‖Q‖ ^ ((reg.1.1 : ℝ) / d + (-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d) *
        ‖Complex.log Q‖ ^ (reg.1.2 + reg.2 1) := by
    rw [Real.rpow_add hx0, pow_add]
    ring
  rw [hrearr]
  have hp' : ‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1)) * (1 + Real.log ‖Q‖) ^ (reg.1.2 + reg.2 1) ≤ C0 := by
    rw [mul_comm]
    exact hpoly _ hQ1
  calc ‖Q‖ ^ ((reg.1.1 : ℝ) / d + (-(reg.2 0 : ℝ) - (reg.2 1 : ℝ)) / d) *
        ‖Complex.log Q‖ ^ (reg.1.2 + reg.2 1)
      ≤ ‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1) - (N : ℝ) / d) * ‖Complex.log Q‖ ^ (reg.1.2 + reg.2 1) :=
        mul_le_mul_of_nonneg_right hpow1 (by positivity)
    _ = ‖Q‖ ^ (-(N : ℝ) / d) * (‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1)) * ‖Complex.log Q‖ ^ (reg.1.2 + reg.2 1)) := by
        rw [hsplit]; ring
    _ ≤ ‖Q‖ ^ (-(N : ℝ) / d) * (‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1)) *
          ((1 + Real.pi) ^ (reg.1.2 + reg.2 1) * (1 + Real.log ‖Q‖) ^ (reg.1.2 + reg.2 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm (by positivity)) (by positivity)
    _ = ‖Q‖ ^ (-(N : ℝ) / d) * ((1 + Real.pi) ^ (reg.1.2 + reg.2 1) *
          (‖Q‖ ^ (-((π.2.2.2 : ℝ) + 1)) * (1 + Real.log ‖Q‖) ^ (reg.1.2 + reg.2 1))) := by ring
    _ ≤ ‖Q‖ ^ (-(N : ℝ) / d) * ((1 + Real.pi) ^ (reg.1.2 + reg.2 1) * C0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp' (by positivity)) (by positivity)
    _ = C0 * (1 + Real.pi) ^ (reg.1.2 + reg.2 1) * ‖Q‖ ^ (-(N : ℝ) / d) := by ring

/-- The open parameter set of the Taylor expansion: inner clock below `B0`, bounded point in `room`. -/
private def chargeUpper (θ₀ α₀ : ℝ) (upper : Bool) (room : Set (ComplexSpace a)) (B0 : ℝ) :
    Set (ℂ × ComplexSpace a) :=
  {x | x.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖x.1‖ < B0 ∧ x.2 ∈ room}

private theorem chargeUpper_isOpen (θ₀ α₀ : ℝ) (upper : Bool) {room : Set (ComplexSpace a)}
    (hroom : IsOpen room) (B0 : ℝ) : IsOpen (chargeUpper θ₀ α₀ upper room B0) := by
  have h1 : IsOpen {x : ℂ × ComplexSpace a | x.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
    (additiveInnerRoom_isOpen θ₀ α₀ upper).preimage continuous_fst
  have h2 : IsOpen {x : ℂ × ComplexSpace a | ‖x.1‖ < B0} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h3 : IsOpen {x : ℂ × ComplexSpace a | x.2 ∈ room} := hroom.preimage continuous_snd
  unfold chargeUpper
  exact h1.inter (h2.inter h3)

/-- The radius of the Taylor expansion at bound `B0`. -/
private noncomputable def chargeRadius (d : ℕ) (r B0 : ℝ) : ℝ :=
  1 / 2 / ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)))

/-- The Taylor expansion of one fringe function in the two charge arguments `(s, t)`, at the
radius `chargeRadius d r B0`: analytic coefficients, coefficient bounds and truncation error. -/
private theorem chargeTaylor_apply (d : ℕ) (hd : 0 < d) {θ₀ α₀ r : ℝ} {upper : Bool}
    {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀) (hr : 16 * (d : ℝ) + 32 ≤ r)
    (hroom : IsOpen room) {B0 M : ℝ} (hB0 : 1 ≤ B0)
    (gjf : ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (hA : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => gjf p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room})
    (hM : ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, ∀ ζ ∈ chargeZ r,
      ∀ w ∈ room, ‖gjf q ζ w‖ ≤ M) :
    (∀ i k : ℕ, AnalyticOnNhd ℂ (fun x => chargeTaylorCoeff
        (fun x s t => gjf x.1 (chargeZeta d x.1 s t) x.2) i k x)
      (chargeUpper θ₀ α₀ upper room B0)) ∧
    (∀ i k : ℕ, ∀ x ∈ chargeUpper θ₀ α₀ upper room B0,
      ‖chargeTaylorCoeff (fun x s t => gjf x.1 (chargeZeta d x.1 s t) x.2) i k x‖ ≤
        M / chargeRadius d r B0 ^ i / chargeRadius d r B0 ^ k) ∧
    (∀ K : ℕ, ∀ x ∈ chargeUpper θ₀ α₀ upper room B0,
      ∀ s ∈ Metric.ball (0 : ℂ) (chargeRadius d r B0 / 2),
      ∀ t ∈ Metric.ball (0 : ℂ) (chargeRadius d r B0 / 2),
        ‖gjf x.1 (chargeZeta d x.1 s t) x.2 -
            ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
              chargeTaylorCoeff (fun x s t => gjf x.1 (chargeZeta d x.1 s t) x.2) i k x *
                s ^ i * t ^ k‖ ≤
          2 * ((K : ℝ) + 1) * M * ((‖s‖ + ‖t‖) / chargeRadius d r B0) ^ K) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) := by
    have h1 : 0 ≤ B0 ^ ((1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
    have h2 := Real.log_nonneg hB0
    have h3 := Real.pi_pos
    exact mul_pos (by linarith) (by linarith)
  have hρpos : 0 < chargeRadius d r B0 := by
    unfold chargeRadius
    exact div_pos (by linarith) hden
  have hK : chargeRadius d r B0 *
      ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ≤ 1 / 2 := by
    unfold chargeRadius
    rw [div_mul_cancel₀ _ hden.ne']
  have hU := chargeUpper_isOpen θ₀ α₀ upper hroom B0
  have hFA := chargeZeta_taylor_analytic d hd hθ₀ hB0 hρpos hr hK gjf hA
  have hM' : ∀ x ∈ chargeUpper θ₀ α₀ upper room B0, ∀ s ∈ Metric.ball (0 : ℂ) (chargeRadius d r B0),
      ∀ t ∈ Metric.ball (0 : ℂ) (chargeRadius d r B0),
        ‖gjf x.1 (chargeZeta d x.1 s t) x.2‖ ≤ M := by
    intro x hx s hs t ht
    obtain ⟨hq, hqB, hw⟩ := hx
    have hq1 : 1 ≤ ‖x.1‖ := by
      have h1 : θ₀ < x.1.re := hq.1
      have h2 : x.1.re ≤ ‖x.1‖ := Complex.re_le_norm x.1
      linarith
    have hs' : ‖s‖ ≤ chargeRadius d r B0 := by
      have := mem_ball_zero_iff.mp hs
      exact this.le
    have ht' : ‖t‖ ≤ chargeRadius d r B0 := by
      have := mem_ball_zero_iff.mp ht
      exact this.le
    have hzmem : chargeZeta d x.1 s t ∈ chargeZ r :=
      chargeZeta_mem d hd hr hB0 hρpos.le x.1 s t hq1 hqB.le hs' ht' hK
    exact hM x.1 hq _ hzmem x.2 hw
  obtain ⟨c1, c2, c3⟩ := chargeTaylor2 hU hρpos hFA hM'
  exact ⟨fun i k => c1 i k, fun i k x hx => c2 i k x hx, fun K x hx s hs t ht => c3 K x hx s hs t ht⟩

/-- The moment coefficients are analytic on the inner room times the bounded room. -/
private theorem chargeMomentCoeff_analyticOn (d : ℕ) (hd : 0 < d) {θ₀ α₀ r : ℝ} {upper : Bool}
    {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀) (hr : 16 * (d : ℝ) + 32 ≤ r)
    (hroom : IsOpen room) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (hgA : ∀ (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ), AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => gn π j p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room})
    (hgB : ∀ (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ), ∃ M : ℝ, ∀ q ∈ additiveInnerRoom θ₀ α₀ upper,
      ∀ ζ ∈ chargeZ r, ∀ w ∈ room, ‖gn π j q ζ w‖ ≤ M)
    (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × ComplexSpace a => chargeMomentCoeff d gn π I k x)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ room) := by
  intro x0 hx0
  have hB0 : 1 ≤ ‖x0.1‖ + 1 := by linarith [norm_nonneg x0.1]
  have hx0U : x0 ∈ chargeUpper θ₀ α₀ upper room (‖x0.1‖ + 1) :=
    ⟨hx0.1, by linarith, hx0.2⟩
  have hterm : ∀ j ∈ Finset.range (I + 1), AnalyticAt ℂ
      (fun x : ℂ × ComplexSpace a => if d * j ≤ I then
        chargeTaylorCoeff (chargeTaylorFun d gn π j) (I - d * j) k x else 0) x0 := by
    intro j _
    by_cases hj : d * j ≤ I
    · simp only [hj, if_true]
      obtain ⟨M, hM⟩ := hgB π j
      obtain ⟨hco, _, _⟩ := chargeTaylor_apply d hd hθ₀ hr hroom hB0 (gn π j) (hgA π j) hM
      exact hco (I - d * j) k x0 hx0U
    · simp only [hj, if_false]
      exact analyticAt_const
  have hsum := Finset.analyticAt_sum (Finset.range (I + 1)) hterm
  unfold chargeMomentCoeff
  rwa [Finset.sum_fn] at hsum

private theorem analyticOnNhd_fsum {ι : Type*} (N : Finset ι) (f : ι → (ℂ × ComplexSpace a) → ℂ)
    (s : Set (ℂ × ComplexSpace a)) (h : ∀ i ∈ N, AnalyticOnNhd ℂ (f i) s) :
    AnalyticOnNhd ℂ (fun x => ∑ i ∈ N, f i x) s := by
  have := Finset.analyticOnNhd_sum (𝕜 := ℂ) N h
  rwa [Finset.sum_fn] at this

private theorem chargeQFactor_analyticOn (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => chargeQFactor d π q) {q | 0 < q.re} := by
  intro q hq
  have hslit : q ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hq)
  unfold chargeQFactor chargePower
  exact (AnalyticAt.cpow analyticAt_id analyticAt_const (by simpa using hslit)).mul
    ((AnalyticAt.clog analyticAt_id (by simpa using hslit)).pow _)

/-- The bounded formal coefficients are analytic on the inner room times the bounded room. -/
private theorem chargeBoundedFormalAux_analyticOn (d : ℕ) {θ₀ α₀ : ℝ}
    {upper : Bool} {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀) (P : Finset (ℤ × ℤ × ℕ × ℕ))
    (m : ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → ℂ × ComplexSpace a → ℂ)
    (hm : ∀ π I k, AnalyticOnNhd ℂ (m π I k) (additiveInnerRoom θ₀ α₀ upper ×ˢ room))
    (π' : ℤ × ℕ) (κ : Fin 2 → ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × ComplexSpace a => chargeBoundedFormalAux d P m π' κ x)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ room) := by
  unfold chargeBoundedFormalAux
  apply analyticOnNhd_fsum
  intro π _
  apply analyticOnNhd_fsum
  intro I _
  apply analyticOnNhd_fsum
  intro k _
  by_cases hc : chargeRegroup d π I k = (π', κ)
  · simp only [if_pos hc]
    have hq : AnalyticOnNhd ℂ (fun x : ℂ × ComplexSpace a => chargeQFactor d π x.1)
        (additiveInnerRoom θ₀ α₀ upper ×ˢ room) := by
      apply (chargeQFactor_analyticOn d π).comp analyticOnNhd_fst
      intro x hx
      have h1 : θ₀ < x.1.re := hx.1.1
      show 0 < x.1.re
      linarith
    exact hq.mul (hm π I k)
  · simp only [if_neg hc]
    exact analyticOnNhd_const

/-- The moment coefficient may be summed over any range `[0, A)` containing `[0, I]`. -/
private theorem chargeMomentCoeff_range (d : ℕ) (hd : 0 < d) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ →
    (Fin 5 → ℂ) → ComplexSpace a → ℂ) (π : ℤ × ℤ × ℕ × ℕ) (I k A : ℕ) (hIA : I < A)
    (x : ℂ × ComplexSpace a) :
    chargeMomentCoeff d gn π I k x =
      ∑ j ∈ Finset.range A, (if d * j ≤ I then
        chargeTaylorCoeff (chargeTaylorFun d gn π j) (I - d * j) k x else 0) := by
  unfold chargeMomentCoeff
  apply Finset.sum_subset (Finset.range_mono (show I + 1 ≤ A by omega))
  intro j _ hj
  have hjI : I < j := by
    have := Finset.mem_range.not.mp hj
    have hjd : j ≤ d * j := Nat.le_mul_of_pos_left j hd
    omega
  rw [if_neg (by have hjd : j ≤ d * j := Nat.le_mul_of_pos_left j hd; omega)]

/-- Large `I` forces degree at least `N` in the regrouped indexing. -/
private theorem chargeRegroup_deg_ge (d N Mmax : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hM : chargeShift d π ≤ Mmax) (I k : ℕ) (hI : N + Mmax ≤ I) :
    N ≤ (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 := by
  simp only [chargeRegroup, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := min_le_right I (chargeShift d π)
  have := min_le_right k (chargeShift d π)
  have := min_le_left I (chargeShift d π)
  omega

/-- A small degree forces both indices below `N + Mmax`. -/
private theorem chargeRegroup_lt_of_deg (d N Mmax : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hM : chargeShift d π ≤ Mmax) (I k : ℕ)
    (hdeg : (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N) :
    I < N + Mmax ∧ k < N + Mmax := by
  simp only [chargeRegroup, Matrix.cons_val_zero, Matrix.cons_val_one] at hdeg ⊢
  have h1 := min_le_right I (chargeShift d π)
  have h2 := min_le_right k (chargeShift d π)
  constructor
  · omega
  · omega

/-- For every `(I, k)`, a tail constant that is valid whenever the degree is at least `N`. -/
private theorem chargeTail_const (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 1 ≤ N)
    (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℂ, Q ≠ 0 → 1 ≤ ‖Q‖ →
      N ≤ (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 →
      ‖chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
          (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k)‖ ≤
        C * ‖Q‖ ^ (-(N : ℝ) / d) := by
  by_cases hdeg : N ≤ (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1
  · obtain ⟨C, hC, h⟩ := chargeTail_norm_le d hd N hN π I k hdeg
    exact ⟨C, hC, fun Q hQ hQ1 _ => h Q hQ hQ1⟩
  · exact ⟨0, le_refl _, fun Q _ _ h => absurd h hdeg⟩

/-- The bounded sum of one prefactor, in the Taylor-index form used by the cancellation. -/
private theorem chargeBpi_reindex (d : ℕ) (hd : 0 < d) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ →
    (Fin 5 → ℂ) → ComplexSpace a → ℂ) (π : ℤ × ℤ × ℕ × ℕ) (q Q : ℂ) (w : ComplexSpace a)
    (N Bd : ℕ) :
    ∑ I ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd,
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0) =
      ∑ j ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd, ∑ i ∈ Finset.range Bd,
        (if d * j + i < Bd then
          (if (chargeRegroup d π (d * j + i) k).2 0 + (chargeRegroup d π (d * j + i) k).2 1 < N then
            (chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k))) *
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
          else 0)
        else 0) := by
  have hstep := chargeMoment_reindex d Bd Bd (fun j i k => chargeTaylorCoeff
    (chargeTaylorFun d gn π j) i k (q, w))
    (fun I k => chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
      (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k)))
    (fun I k => (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N)
  have hL : ∑ I ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd,
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0) =
      ∑ I ∈ Finset.range Bd, ∑ k ∈ Finset.range Bd, ∑ j ∈ Finset.range Bd,
        (if d * j ≤ I then
          (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
            (chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))) *
              chargeTaylorCoeff (chargeTaylorFun d gn π j) (I - d * j) k (q, w)
          else 0)
        else 0) := by
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro k hk
    have hIB : I < Bd := Finset.mem_range.mp hI
    rw [chargeMomentCoeff_range d hd gn π I k Bd hIB (q, w)]
    split_ifs with hp
    · simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    · symm
      apply Finset.sum_eq_zero
      intro j _
      split_ifs <;> simp
  rw [hL]
  exact hstep

/-- The Taylor-truncated fringe of one prefactor in the reindexed `(j, i, k)` form. -/
private theorem chargeTaylorPart_eq (d : ℕ) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ →
    (Fin 5 → ℂ) → ComplexSpace a → ℂ) (π : ℤ × ℤ × ℕ × ℕ) (q Q : ℂ) (w : ComplexSpace a)
    (K : ℕ) :
    chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
        ∑ j ∈ Finset.range K, chargePower d (-1) Q ^ (d * j) *
          ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
            chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
              (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k) =
      ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (if i + k < K then
          chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
            (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
            chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
        else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_triangle_eq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

/-- A double sum over `[0, a)²` equals the one over `[0, M)²` when the summand vanishes outside. -/
private theorem sum_square_zero_extend (f : ℕ → ℕ → ℂ) {a M : ℕ} (haM : a ≤ M)
    (hz : ∀ I k, (a ≤ I ∨ a ≤ k) → f I k = 0) :
    ∑ I ∈ Finset.range a, ∑ k ∈ Finset.range a, f I k =
      ∑ I ∈ Finset.range M, ∑ k ∈ Finset.range M, f I k := by
  calc ∑ I ∈ Finset.range a, ∑ k ∈ Finset.range a, f I k
      = ∑ I ∈ Finset.range a, ∑ k ∈ Finset.range M, f I k := by
        apply Finset.sum_congr rfl
        intro I _
        apply Finset.sum_subset (Finset.range_mono haM)
        intro k _ hk
        exact hz I k (Or.inr (by simpa using hk))
    _ = ∑ I ∈ Finset.range M, ∑ k ∈ Finset.range M, f I k := by
        apply Finset.sum_subset (Finset.range_mono haM)
        intro I _ hI
        apply Finset.sum_eq_zero
        intro k _
        exact hz I k (Or.inl (by simpa using hI))

/-- Large `k` forces degree at least `N` in the regrouped indexing. -/
private theorem chargeRegroup_deg_ge_k (d N Mmax : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hM : chargeShift d π ≤ Mmax) (I k : ℕ) (hk : N + Mmax ≤ k) :
    N ≤ (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 := by
  simp only [chargeRegroup, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := min_le_right k (chargeShift d π)
  have := min_le_left k (chargeShift d π)
  omega

/-- The bounded sum of one prefactor does not change when the box is enlarged. -/
private theorem chargeBpi_box_ext (d N Mmax K : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hM : chargeShift d π ≤ Mmax) (hK : N + Mmax ≤ K) (F : ℕ → ℕ → ℂ)
    (hF : ∀ I k, N + Mmax ≤ I ∨ N + Mmax ≤ k →
      (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then F I k else 0) = 0) :
    ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then F I k else 0) =
      ∑ I ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then F I k else 0) := by
  apply sum_square_zero_extend _ hK
  intro I k h
  rcases h with h | h
  · exact hF I k (Or.inl h)
  · exact hF I k (Or.inr h)

/-- Lemma B core: the Taylor-truncated fringe of one prefactor minus its bounded sum is a sum over
tail indices only. -/
private theorem chargeLemmaB_core (d : ℕ) (hd : 0 < d) (N Mmax : ℕ) (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ →
    (Fin 5 → ℂ) → ComplexSpace a → ℂ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : chargeShift d π ≤ Mmax)
    (q Q : ℂ) (w : ComplexSpace a) (K : ℕ) (hK : 2 * (N + Mmax) ≤ K) :
    (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
        ∑ j ∈ Finset.range K, chargePower d (-1) Q ^ (d * j) *
          ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
            chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
              (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) -
      ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0) =
      ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (if j < K ∧ i + k < K ∧
            ¬ (d * j + i < K ∧ (chargeRegroup d π (d * j + i) k).2 0 +
                (chargeRegroup d π (d * j + i) k).2 1 < N) then
          chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
            (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
            chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
        else 0) := by
  rw [chargeTaylorPart_eq d gn π q Q w K]
  rw [chargeBpi_box_ext d N Mmax K π hπ (by omega) (fun I k => chargeQFactor d π q *
    chargeMomentCoeff d gn π I k (q, w) * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
      (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k)))]
  · rw [chargeBpi_reindex d (by omega) gn π q Q w N K]
    have hK' : ∀ j i k, d * j + i < K →
        (chargeRegroup d π (d * j + i) k).2 0 + (chargeRegroup d π (d * j + i) k).2 1 < N →
        j < K ∧ i + k < K := by
      intro j i k h1 h2
      have hlt := chargeRegroup_lt_of_deg d N Mmax π hπ (d * j + i) k h2
      have hjd : j ≤ d * j := Nat.le_mul_of_pos_left j hd
      obtain ⟨hl1, hl2⟩ := hlt
      constructor <;> omega
    exact chargeTrunc_sub_bounded d K K le_rfl
      (fun j i k => chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w))
      (fun I k => chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
        (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k)))
      (fun I k => (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N) hK'
  · intro I k h
    rcases h with h | h
    · rw [if_neg]
      have := chargeRegroup_deg_ge d N Mmax π hπ I k (by omega)
      omega
    · rw [if_neg]
      have := chargeRegroup_deg_ge_k d N Mmax π hπ I k (by omega)
      omega

/-- The `q`-factor of a fringe prefactor is bounded for `1 ≤ ‖q‖ ≤ B`. -/
private theorem chargeQFactor_bound (d : ℕ) (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ) {B : ℝ}
    (hB : 1 ≤ B) :
    ∃ Qf : ℝ, 0 ≤ Qf ∧ ∀ q : ℂ, 1 ≤ ‖q‖ → ‖q‖ ≤ B → ‖chargeQFactor d π q‖ ≤ Qf := by
  have hB1 : (1 : ℝ) ≤ B + 1 := by linarith
  have hlog1 : 0 ≤ Real.log (B + 1) := Real.log_nonneg hB1
  have hL0 : 0 ≤ Real.log (B + 1) + Real.pi := by linarith [Real.pi_pos]
  refine ⟨(B + 1) ^ (|π.1| : ℝ) * (Real.log (B + 1) + Real.pi) ^ π.2.2.1,
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg hL0 _), fun q hq1 hqB => ?_⟩
  unfold chargeQFactor
  rw [norm_mul, norm_pow, norm_chargePower]
  have hq0 : 0 < ‖q‖ := by linarith
  have hqB1 : ‖q‖ ≤ B + 1 := by linarith
  have hlogq : ‖Complex.log q‖ ≤ Real.log (B + 1) + Real.pi := by
    refine (norm_complex_log_le q).trans ?_
    rw [abs_of_nonneg (Real.log_nonneg hq1)]
    have := Real.log_le_log (by linarith) hqB1
    linarith
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : ‖q‖ ^ ((π.1 : ℝ) / d) ≤ (B + 1) ^ (|π.1| : ℝ) := by
    rcases le_total 0 ((π.1 : ℝ) / d) with hs | hs
    · have h1 : ‖q‖ ^ ((π.1 : ℝ) / d) ≤ (B + 1) ^ ((π.1 : ℝ) / d) :=
        Real.rpow_le_rpow hq0.le hqB1 hs
      have hπ0 : (0 : ℝ) ≤ (π.1 : ℝ) := by
        by_contra hneg
        push_neg at hneg
        have : (π.1 : ℝ) / d < 0 := div_neg_of_neg_of_pos hneg (by linarith)
        linarith
      have h2 : (B + 1) ^ ((π.1 : ℝ) / d) ≤ (B + 1) ^ (|π.1| : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hB1
        rw [abs_of_nonneg (by exact_mod_cast hπ0)]
        exact div_le_self hπ0 hdr
      exact h1.trans h2
    · have h1 : ‖q‖ ^ ((π.1 : ℝ) / d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 hs
      have h2 : (1 : ℝ) ≤ (B + 1) ^ (|π.1| : ℝ) := Real.one_le_rpow hB1 (abs_nonneg _)
      linarith
  have hlogpow : ‖Complex.log q‖ ^ π.2.2.1 ≤ (Real.log (B + 1) + Real.pi) ^ π.2.2.1 :=
    pow_le_pow_left₀ (norm_nonneg _) hlogq _
  exact mul_le_mul hpow hlogpow (pow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (by linarith) _)

/-- Lemma B tail: the tail sum of one prefactor is `O(‖Q‖^{-N/d})` with a constant independent of
`q`, `Q`, `w`. -/
private theorem chargeLemmaB_tail (d : ℕ) (hd : 0 < d) (N Mmax K : ℕ) (hN : 1 ≤ N)
    (hK : 2 * (N + Mmax) ≤ K) (π : ℤ × ℤ × ℕ × ℕ) (hπ : chargeShift d π ≤ Mmax)
    (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    {θ₀ α₀ r : ℝ} {upper : Bool} {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀)
    (hr : 16 * (d : ℝ) + 32 ≤ r) (hroom : IsOpen room) {B : ℝ} (hB : 1 ≤ B) (G : ℝ) (hG : 0 < G)
    (hgA : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => gn π j p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room})
    (hgB : ∀ j : ℕ, ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, ∀ ζ ∈ chargeZ r,
      ∀ w ∈ room, ‖gn π j q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (q Q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → 1 ≤ ‖q‖ → ‖q‖ ≤ B → w ∈ room → Q ≠ 0 → 1 ≤ ‖Q‖ →
      ‖∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
          (if j < K ∧ i + k < K ∧ ¬ (d * j + i < K ∧ (chargeRegroup d π (d * j + i) k).2 0 +
              (chargeRegroup d π (d * j + i) k).2 1 < N) then
            chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
          else 0)‖ ≤ Cb * ‖Q‖ ^ (-(N : ℝ) / d) := by
  have hB0 : (1 : ℝ) ≤ B + 1 := by linarith
  obtain ⟨Qf, hQf0, hQf⟩ := chargeQFactor_bound d hd π hB
  choose Ct hCt0 hCt using fun I k => chargeTail_const d hd N hN π I k
  set ρ := chargeRadius d r (B + 1) with hρ
  have hCj : ∀ j : ℕ, ∀ i k : ℕ, ∀ q : ℂ, ∀ w : ComplexSpace a,
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < B + 1 → w ∈ room →
      ‖chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)‖ ≤
        G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k := by
    intro j i k q w hq hqB hw
    have hM : ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, ∀ ζ ∈ chargeZ r,
        ∀ w ∈ room, ‖gn π j q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := fun q hq ζ hζ w hw =>
      hgB j q hq ζ hζ w hw
    obtain ⟨_, c2, _⟩ := chargeTaylor_apply d hd hθ₀ hr hroom hB0 (gn π j) (hgA j) hM
    exact c2 i k (q, w) ⟨hq, hqB, hw⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    unfold chargeRadius
    have h1 : 0 ≤ (B + 1) ^ ((1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
    have h2 := Real.log_nonneg hB0
    have h3 := Real.pi_pos
    have hr0 : 0 < r := by have : (0 : ℝ) ≤ 16 * (d : ℝ) := by positivity
                           linarith
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  refine ⟨∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
    Qf * (G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k) * Ct (d * j + i) k, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg hQf0
      (div_nonneg (div_nonneg (mul_nonneg (pow_nonneg hG.le _) (Nat.cast_nonneg _))
        (pow_nonneg hρ0.le _)) (pow_nonneg hρ0.le _))) (hCt0 _ _)
  · intro q Q w hq hq1 hqB hw hQ hQ1
    have hQ0 : 0 < ‖Q‖ := by linarith
    have hX0 : 0 ≤ ‖Q‖ ^ (-(N : ℝ) / d) := Real.rpow_nonneg hQ0.le _
    have key : ∀ j ∈ Finset.range K, ∀ i ∈ Finset.range K, ∀ k ∈ Finset.range K,
        ‖(if j < K ∧ i + k < K ∧ ¬ (d * j + i < K ∧ (chargeRegroup d π (d * j + i) k).2 0 +
              (chargeRegroup d π (d * j + i) k).2 1 < N) then
            chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
          else 0)‖ ≤
        Qf * (G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k) * Ct (d * j + i) k *
          ‖Q‖ ^ (-(N : ℝ) / d) := by
      intro j _ i _ k _
      by_cases hc : j < K ∧ i + k < K ∧ ¬ (d * j + i < K ∧ (chargeRegroup d π (d * j + i) k).2 0 +
          (chargeRegroup d π (d * j + i) k).2 1 < N)
      · rw [if_pos hc]
        have hdeg : N ≤ (chargeRegroup d π (d * j + i) k).2 0 +
            (chargeRegroup d π (d * j + i) k).2 1 := by
          by_cases hI : d * j + i < K
          · have := hc.2.2
            by_contra hlt
            exact this ⟨hI, by omega⟩
          · exact chargeRegroup_deg_ge d N Mmax π hπ (d * j + i) k (by omega)
        have hm := hCt (d * j + i) k Q hQ hQ1 hdeg
        have hqf := hQf q hq1 hqB
        have hcj := hCj j i k q w hq (by linarith) hw
        rw [norm_mul, norm_mul]
        calc ‖chargeQFactor d π q‖ * ‖chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
                (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)‖ *
              ‖chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)‖
            ≤ Qf * (Ct (d * j + i) k * ‖Q‖ ^ (-(N : ℝ) / d)) *
                (G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k) :=
              mul_le_mul (mul_le_mul hqf hm (norm_nonneg _) hQf0) hcj (norm_nonneg _)
                (mul_nonneg hQf0 (mul_nonneg (hCt0 _ _) hX0))
          _ = Qf * (G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k) * Ct (d * j + i) k *
                ‖Q‖ ^ (-(N : ℝ) / d) := by ring
      · rw [if_neg hc, norm_zero]
        have hBt : 0 ≤ Qf * (G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k) * Ct (d * j + i) k :=
          mul_nonneg (mul_nonneg hQf0
            (div_nonneg (div_nonneg (mul_nonneg (pow_nonneg hG.le _) (Nat.cast_nonneg _))
              (pow_nonneg hρ0.le _)) (pow_nonneg hρ0.le _))) (hCt0 _ _)
        exact mul_nonneg hBt hX0
    calc ‖∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
          (if j < K ∧ i + k < K ∧ ¬ (d * j + i < K ∧ (chargeRegroup d π (d * j + i) k).2 0 +
              (chargeRegroup d π (d * j + i) k).2 1 < N) then
            chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
          else 0)‖
        ≤ ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
          Qf * (G ^ (j + 1) * (j.factorial : ℝ) / ρ ^ i / ρ ^ k) * Ct (d * j + i) k *
            ‖Q‖ ^ (-(N : ℝ) / d) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k hk => key j hj i hi k hk)))
      _ = _ := by simp only [Finset.sum_mul]

/-- Weighted geometric bound: `Σ_{j<J} |D j| x^{-j} ≤ 2 E G` when `D j = O(E G^{j+1} j!)` and
`G J ≤ x / 2`. -/
private theorem chargeWeighted_geom_le (E G x : ℝ) (hE : 0 ≤ E) (hG : 0 < G) (hx : 0 < x)
    (J : ℕ) (hJ : G * J ≤ x / 2) (D : ℕ → ℝ)
    (hD : ∀ j, j < J → |D j| ≤ E * G ^ (j + 1) * (j.factorial : ℝ)) :
    ∑ j ∈ Finset.range J, |D j| * (x ^ j)⁻¹ ≤ 2 * (E * G) := by
  set t : ℕ → ℝ := fun j => E * G ^ (j + 1) * (j.factorial : ℝ) * (x ^ j)⁻¹ with ht
  have htnn : ∀ j, 0 ≤ t j := fun j => by
    simp only [ht]
    have : 0 ≤ (x ^ j)⁻¹ := by positivity
    positivity
  have hstep : ∀ j, j + 1 < J → t (j + 1) ≤ t j / 2 := by
    intro j hj
    have hj' : ((j : ℝ) + 1) ≤ J := by
      have : j + 1 ≤ J := hj.le
      exact_mod_cast this
    have hGj : G * ((j : ℝ) + 1) ≤ x / 2 := by
      have := mul_le_mul_of_nonneg_left hj' hG.le
      linarith
    have hratio : t (j + 1) = t j * (G * ((j : ℝ) + 1) / x) := by
      simp only [ht, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
      field_simp
    have hr : G * ((j : ℝ) + 1) / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hx]
      linarith
    rw [hratio]
    have := htnn j
    nlinarith
  have hsum := chargeGeom_sum_le (t := t) J (htnn 0) hstep
  calc ∑ j ∈ Finset.range J, |D j| * (x ^ j)⁻¹ ≤ ∑ j ∈ Finset.range J, t j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjJ : j < J := Finset.mem_range.mp hj
        have hinv : 0 ≤ (x ^ j)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (hD j hjJ) hinv
    _ ≤ 2 * t 0 := hsum
    _ = 2 * (E * G) := by simp [ht]

/-- Complex weighted geometric bound: `Σ_{j<J} ‖D j‖ x^{-j} ≤ 2 E G` when `D j = O(E G^{j+1} j!)` and
`G J ≤ x / 2`. -/
private theorem chargeWeighted_geom_le_c (E G x : ℝ) (hE : 0 ≤ E) (hG : 0 < G) (hx : 0 < x)
    (J : ℕ) (hJ : G * J ≤ x / 2) (D : ℕ → ℂ)
    (hD : ∀ j, j < J → ‖D j‖ ≤ E * G ^ (j + 1) * (j.factorial : ℝ)) :
    ∑ j ∈ Finset.range J, ‖D j‖ * (x ^ j)⁻¹ ≤ 2 * (E * G) := by
  set t : ℕ → ℝ := fun j => E * G ^ (j + 1) * (j.factorial : ℝ) * (x ^ j)⁻¹ with ht
  have htnn : ∀ j, 0 ≤ t j := fun j => by
    simp only [ht]
    have : 0 ≤ (x ^ j)⁻¹ := by positivity
    positivity
  have hstep : ∀ j, j + 1 < J → t (j + 1) ≤ t j / 2 := by
    intro j hj
    have hj' : ((j : ℝ) + 1) ≤ J := by
      have : j + 1 ≤ J := hj.le
      exact_mod_cast this
    have hGj : G * ((j : ℝ) + 1) ≤ x / 2 := by
      have := mul_le_mul_of_nonneg_left hj' hG.le
      linarith
    have hratio : t (j + 1) = t j * (G * ((j : ℝ) + 1) / x) := by
      simp only [ht, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
      field_simp
    have hr : G * ((j : ℝ) + 1) / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hx]
      linarith
    rw [hratio]
    have := htnn j
    nlinarith
  have hsum := chargeGeom_sum_le (t := t) J (htnn 0) hstep
  calc ∑ j ∈ Finset.range J, ‖D j‖ * (x ^ j)⁻¹ ≤ ∑ j ∈ Finset.range J, t j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjJ : j < J := Finset.mem_range.mp hj
        have hinv : 0 ≤ (x ^ j)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (hD j hjJ) hinv
    _ ≤ 2 * t 0 := hsum
    _ = 2 * (E * G) := by simp [ht]

/-- The tail of an order-`j` series from `j = K` on: a shifted weighted geometric bound. -/
private theorem chargeTail_geom_le (G x : ℝ) (hG : 0 < G) (hx : 0 < x) (K J : ℕ)
    (hJ : G * J ≤ x / 2) (D : ℕ → ℂ)
    (hD : ∀ m, m < J - K → ‖D (K + m)‖ ≤ G ^ (K + m + 1) * ((K + m).factorial : ℝ)) :
    ∑ m ∈ Finset.range (J - K), ‖D (K + m)‖ * (x ^ (K + m))⁻¹ ≤
      2 * (G ^ (K + 1) * (K.factorial : ℝ) * (x ^ K)⁻¹) := by
  set t : ℕ → ℝ := fun m => G ^ (K + m + 1) * ((K + m).factorial : ℝ) * (x ^ (K + m))⁻¹ with ht
  have htnn : ∀ m, 0 ≤ t m := fun m => by
    simp only [ht]
    have : 0 ≤ (x ^ (K + m))⁻¹ := by positivity
    positivity
  have hstep : ∀ m, m + 1 < J - K → t (m + 1) ≤ t m / 2 := by
    intro m hm
    have hm' : ((K : ℝ) + m + 1) ≤ J := by
      have : K + m + 1 ≤ J := by omega
      exact_mod_cast this
    have hGj : G * ((K : ℝ) + m + 1) ≤ x / 2 := by
      have := mul_le_mul_of_nonneg_left hm' hG.le
      linarith
    have hratio : t (m + 1) = t m * (G * ((K : ℝ) + m + 1) / x) := by
      simp only [ht, show K + (m + 1) = K + m + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        pow_succ, Nat.cast_succ]
      field_simp
      push_cast
      ring
    have hr : G * ((K : ℝ) + m + 1) / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hx]
      linarith
    rw [hratio]
    have := htnn m
    nlinarith
  have hsum := chargeGeom_sum_le (t := t) (J - K) (htnn 0) hstep
  calc ∑ m ∈ Finset.range (J - K), ‖D (K + m)‖ * (x ^ (K + m))⁻¹
      ≤ ∑ m ∈ Finset.range (J - K), t m := by
        apply Finset.sum_le_sum
        intro m hm
        have hmJ : m < J - K := Finset.mem_range.mp hm
        have hinv : 0 ≤ (x ^ (K + m))⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (hD m hmJ) hinv
    _ ≤ 2 * t 0 := hsum
    _ = 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (x ^ K)⁻¹) := by simp [ht]

/-- The two Taylor variables `X = Q^{-1/d}` and `Y = X log Q` are controlled by `‖Q‖^{-1/d}`. -/
private theorem chargeXY_norm_le (d : ℕ) (Q : ℂ) (hQ : 1 ≤ ‖Q‖) :
    ‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖ ≤
      (1 + Real.pi) * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by
  rw [norm_mul, norm_chargePower_neg]
  have hlog0 : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg hQ
  have hX0 : 0 ≤ ‖Q‖ ^ (-(1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
  have hL := norm_complex_log_le Q
  rw [abs_of_nonneg hlog0] at hL
  have hpi := Real.pi_pos
  have h1 : ‖Q‖ ^ (-(1 : ℝ) / d) * ‖Complex.log Q‖ ≤
      ‖Q‖ ^ (-(1 : ℝ) / d) * (Real.log ‖Q‖ + Real.pi) :=
    mul_le_mul_of_nonneg_left hL hX0
  nlinarith [mul_nonneg hX0 (mul_nonneg hlog0 hpi.le)]

/-- The full fringe prefactor is bounded by a power of `‖Q‖` times a power of `1 + log ‖Q‖`. -/
private theorem chargePrefactor_norm_le (d : ℕ) (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ) {B : ℝ}
    (hB : 1 ≤ B) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ q Q : ℂ, 1 ≤ ‖q‖ → ‖q‖ ≤ B → Q ≠ 0 → 1 ≤ ‖Q‖ →
      ‖chargePrefactor d π q Q‖ ≤
        Cp * (‖Q‖ ^ ((π.2.1 : ℝ) / d) * (1 + Real.log ‖Q‖) ^ π.2.2.2) := by
  obtain ⟨Qf, hQf0, hQf⟩ := chargeQFactor_bound d hd π hB
  refine ⟨Qf * (1 + Real.pi) ^ π.2.2.2, mul_nonneg hQf0 (pow_nonneg (by linarith [Real.pi_pos]) _),
    fun q Q hq1 hqB hQ hQ1 => ?_⟩
  have hfac : chargePrefactor d π q Q = chargeQFactor d π q * (chargePower d π.2.1 Q *
      Complex.log Q ^ π.2.2.2) := by
    unfold chargePrefactor chargeQFactor
    ring
  rw [hfac, norm_mul, norm_mul, norm_chargePower, norm_pow]
  have hlog0 : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg hQ1
  have hL := norm_complex_log_le Q
  rw [abs_of_nonneg hlog0] at hL
  have hLpow : ‖Complex.log Q‖ ^ π.2.2.2 ≤ ((1 + Real.pi) * (1 + Real.log ‖Q‖)) ^ π.2.2.2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    nlinarith [Real.pi_pos]
  have hq := hQf q hq1 hqB
  have hQpos : 0 ≤ ‖Q‖ ^ ((π.2.1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
  calc ‖chargeQFactor d π q‖ * (‖Q‖ ^ ((π.2.1 : ℝ) / d) * ‖Complex.log Q‖ ^ π.2.2.2)
      ≤ Qf * (‖Q‖ ^ ((π.2.1 : ℝ) / d) * ((1 + Real.pi) * (1 + Real.log ‖Q‖)) ^ π.2.2.2) :=
        mul_le_mul hq (mul_le_mul_of_nonneg_left hLpow hQpos) (by positivity) hQf0
    _ = Qf * (1 + Real.pi) ^ π.2.2.2 * (‖Q‖ ^ ((π.2.1 : ℝ) / d) *
          (1 + Real.log ‖Q‖) ^ π.2.2.2) := by
        rw [mul_pow]
        ring

/-- Three-term decomposition of the fringe-versus-Taylor difference of one prefactor. -/
private theorem chargeLemmaA_decomp (fr g T w : ℕ → ℂ) (pre : ℂ) (K J : ℕ) (hKJ : K ≤ J) :
    pre * (∑ j ∈ Finset.range J, fr j * w j) - pre * (∑ j ∈ Finset.range K, T j * w j) =
      pre * ((∑ j ∈ Finset.range J, (fr j - g j) * w j) +
        (∑ m ∈ Finset.range (J - K), g (K + m) * w (K + m)) +
        (∑ j ∈ Finset.range K, (g j - T j) * w j)) := by
  obtain ⟨m0, rfl⟩ : ∃ m0, J = K + m0 := ⟨J - K, by omega⟩
  rw [show K + m0 - K = m0 by omega]
  have h1 : ∑ j ∈ Finset.range (K + m0), fr j * w j =
      ∑ j ∈ Finset.range (K + m0), (fr j - g j) * w j +
        ∑ j ∈ Finset.range (K + m0), g j * w j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∑ j ∈ Finset.range (K + m0), g j * w j =
      ∑ j ∈ Finset.range K, g j * w j + ∑ m ∈ Finset.range m0, g (K + m) * w (K + m) :=
    Finset.sum_range_add (fun j => g j * w j) K m0
  have h3 : ∑ j ∈ Finset.range K, g j * w j - ∑ j ∈ Finset.range K, T j * w j =
      ∑ j ∈ Finset.range K, (g j - T j) * w j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, h2]
  linear_combination pre * h3

/-- Lemma A (norm form): the fringe-versus-Taylor difference of one prefactor is bounded by the
three error terms: the fringe-to-limit gap, the `j`-tail and the Taylor remainder. -/
private theorem chargeLemmaA_norm (fr g T : ℕ → ℂ) (Q : ℂ) (hQ : 1 ≤ ‖Q‖) (pre : ℂ)
    (K J : ℕ) (hKJ : K ≤ J) (G E θ : ℝ) (hG : 0 < G) (hE : 0 ≤ E) (hθ : 0 ≤ θ)
    (hGJ : G * J ≤ ‖Q‖ / 2)
    (h1 : ∀ j, j < J → ‖fr j - g j‖ ≤ E * G ^ (j + 1) * (j.factorial : ℝ))
    (h2 : ∀ j, j < J → ‖g j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (h3 : ∀ j, j < K → ‖g j - T j‖ ≤ 2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) * θ ^ K) :
    ‖pre * (∑ j ∈ Finset.range J, fr j * Q⁻¹ ^ j) - pre * (∑ j ∈ Finset.range K, T j * Q⁻¹ ^ j)‖ ≤
      ‖pre‖ * (2 * (E * G) + 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) +
        (∑ j ∈ Finset.range K, 2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ))) * θ ^ K) := by
  have hQpos : 0 < ‖Q‖ := by linarith
  have hw : ∀ j : ℕ, ‖Q⁻¹ ^ j‖ = (‖Q‖ ^ j)⁻¹ := fun j => by
    rw [norm_pow, norm_inv, inv_pow]
  rw [chargeLemmaA_decomp fr g T (fun j => Q⁻¹ ^ j) pre K J hKJ, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hS1 : ‖∑ j ∈ Finset.range J, (fr j - g j) * Q⁻¹ ^ j‖ ≤ 2 * (E * G) := by
    refine (norm_sum_le _ _).trans ?_
    have := chargeWeighted_geom_le_c E G ‖Q‖ hE hG hQpos J hGJ (fun j => fr j - g j) h1
    calc ∑ j ∈ Finset.range J, ‖(fr j - g j) * Q⁻¹ ^ j‖
        = ∑ j ∈ Finset.range J, ‖fr j - g j‖ * (‖Q‖ ^ j)⁻¹ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_mul, hw]
      _ ≤ 2 * (E * G) := this
  have hS2 : ‖∑ m ∈ Finset.range (J - K), g (K + m) * Q⁻¹ ^ (K + m)‖ ≤
      2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) := by
    refine (norm_sum_le _ _).trans ?_
    have := chargeTail_geom_le G ‖Q‖ hG hQpos K J hGJ g
      (fun m hm => h2 (K + m) (by omega))
    calc ∑ m ∈ Finset.range (J - K), ‖g (K + m) * Q⁻¹ ^ (K + m)‖
        = ∑ m ∈ Finset.range (J - K), ‖g (K + m)‖ * (‖Q‖ ^ (K + m))⁻¹ := by
          apply Finset.sum_congr rfl
          intro m _
          rw [norm_mul, hw]
      _ ≤ 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) := by
          have hpow : ∀ m, (‖Q‖ ^ (K + m))⁻¹ = (‖Q‖ ^ (K + m))⁻¹ := fun m => rfl
          exact this
  have hS3 : ‖∑ j ∈ Finset.range K, (g j - T j) * Q⁻¹ ^ j‖ ≤
      (∑ j ∈ Finset.range K, 2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ))) * θ ^ K := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have hinv : ‖Q⁻¹ ^ j‖ ≤ 1 := by
      rw [hw]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hQ)
    calc ‖(g j - T j) * Q⁻¹ ^ j‖ = ‖g j - T j‖ * ‖Q⁻¹ ^ j‖ := norm_mul _ _
      _ ≤ (2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) * θ ^ K) * 1 :=
          mul_le_mul (h3 j hjK) hinv (norm_nonneg _) (by positivity)
      _ = 2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) * θ ^ K := by ring
  calc ‖(∑ j ∈ Finset.range J, (fr j - g j) * Q⁻¹ ^ j) +
        (∑ m ∈ Finset.range (J - K), g (K + m) * Q⁻¹ ^ (K + m)) +
        (∑ j ∈ Finset.range K, (g j - T j) * Q⁻¹ ^ j)‖
      ≤ ‖(∑ j ∈ Finset.range J, (fr j - g j) * Q⁻¹ ^ j) +
        (∑ m ∈ Finset.range (J - K), g (K + m) * Q⁻¹ ^ (K + m))‖ +
        ‖∑ j ∈ Finset.range K, (g j - T j) * Q⁻¹ ^ j‖ := norm_add_le _ _
    _ ≤ (‖∑ j ∈ Finset.range J, (fr j - g j) * Q⁻¹ ^ j‖ +
        ‖∑ m ∈ Finset.range (J - K), g (K + m) * Q⁻¹ ^ (K + m)‖) +
        ‖∑ j ∈ Finset.range K, (g j - T j) * Q⁻¹ ^ j‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ 2 * (E * G) + 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) +
        (∑ j ∈ Finset.range K, 2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ))) * θ ^ K := by
          linarith

/-- Absorption: a power `x^s` times a power of `1 + log x` is `O(x^{-e})` when `s + e ≤ -δ < 0`. -/
private theorem polypow_absorb (s : ℝ) (m : ℕ) {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 < δ)
    (hs : s + e ≤ -δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → x ^ s * (1 + Real.log x) ^ m ≤ C * x ^ (-e) := by
  obtain ⟨Cp, hCp0, hCp⟩ := polylog_decay m hδ
  refine ⟨Cp, hCp0, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsplit : x ^ s = x ^ (-e) * x ^ (s + e) := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have h2 : x ^ (s + e) ≤ x ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hx hs
  have hLm : 0 ≤ (1 + Real.log x) ^ m := pow_nonneg (by linarith) _
  have hXe : 0 ≤ x ^ (-e) := Real.rpow_nonneg hx0.le _
  calc x ^ s * (1 + Real.log x) ^ m
      = x ^ (-e) * (x ^ (s + e) * (1 + Real.log x) ^ m) := by rw [hsplit]; ring
    _ ≤ x ^ (-e) * (x ^ (-δ) * (1 + Real.log x) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hLm) hXe
    _ = x ^ (-e) * ((1 + Real.log x) ^ m * x ^ (-δ)) := by ring
    _ ≤ x ^ (-e) * Cp := mul_le_mul_of_nonneg_left (hCp x hx) hXe
    _ = Cp * x ^ (-e) := by ring

/-- Absorption of an exponential: `x^s (1 + log x)^m e^{-bx} ≤ 2^m x^{-e}` for large `x`. -/
private theorem expabsorb (s : ℝ) (m : ℕ) {b : ℝ} (hb : 0 < b) (e : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x →
      x ^ s * (1 + Real.log x) ^ m * Real.exp (-b * x) ≤ 2 ^ m * x ^ (-e) := by
  obtain ⟨T, hT1, hT⟩ := chargeExpDecay_le_one (s + (m : ℝ) + e) b hb
  refine ⟨T, hT1, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have hlog1 : 0 ≤ 1 + Real.log x := by
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    linarith
  have h1 : (1 + Real.log x) ^ m ≤ (2 * x) ^ m :=
    pow_le_pow_left₀ hlog1 (by linarith) m
  have hpart := hT x hx
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _
  have hexp : 0 ≤ Real.exp (-b * x) := (Real.exp_pos _).le
  have hsplit : x ^ (s + (m : ℝ) + e) * x ^ (-e) = x ^ s * x ^ m := by
    rw [← Real.rpow_add hx0, ← Real.rpow_natCast, ← Real.rpow_add hx0]
    congr 1
    ring
  have hXe : 0 ≤ x ^ (-e) := Real.rpow_nonneg hx0.le _
  calc x ^ s * (1 + Real.log x) ^ m * Real.exp (-b * x)
      ≤ x ^ s * (2 * x) ^ m * Real.exp (-b * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hxs) hexp
    _ = 2 ^ m * (x ^ (s + (m : ℝ) + e) * Real.exp (-b * x)) * x ^ (-e) := by
        rw [mul_pow]
        have : x ^ (s + (m : ℝ) + e) * Real.exp (-b * x) * x ^ (-e) =
            x ^ s * x ^ m * Real.exp (-b * x) := by
          rw [← hsplit]
          ring
        linear_combination (-(2 : ℝ) ^ m) * this
    _ ≤ 2 ^ m * 1 * x ^ (-e) := by
        apply mul_le_mul_of_nonneg_right _ hXe
        exact mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = 2 ^ m * x ^ (-e) := by ring

/-- The fringe-to-limit constant on the anchors `R ∈ [x/8, 8x]`. -/
private theorem chargeE_bound (A c P R x : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hP : 0 ≤ P)
    (hx : 1 ≤ x) (hR1 : x / 8 ≤ R) (hR2 : R ≤ 8 * x) :
    A * (1 + R) ^ P * Real.exp (-c * R) ≤ A * 9 ^ P * x ^ P * Real.exp (-(c / 8) * x) := by
  have h1 : (1 + R) ^ P ≤ (9 * x) ^ P :=
    Real.rpow_le_rpow (by linarith) (by linarith) hP
  have h2 : (9 * x) ^ P = 9 ^ P * x ^ P := Real.mul_rpow (by norm_num) (by linarith)
  have h3 : Real.exp (-c * R) ≤ Real.exp (-(c / 8) * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpos : 0 ≤ Real.exp (-c * R) := (Real.exp_pos _).le
  calc A * (1 + R) ^ P * Real.exp (-c * R)
      ≤ A * (9 * x) ^ P * Real.exp (-c * R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA) hpos
    _ ≤ A * (9 * x) ^ P * Real.exp (-(c / 8) * x) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hA (Real.rpow_nonneg (by linarith) _))
    _ = A * 9 ^ P * x ^ P * Real.exp (-(c / 8) * x) := by rw [h2]; ring

/-- The Taylor parameter `θ = (‖X‖+‖Y‖)/ρ` is at most `c_θ x^{-1/d}(1+log x)`. -/
private theorem chargeTheta_bound (d : ℕ) (Q : ℂ) (hQ : 1 ≤ ‖Q‖) (ρ : ℝ) (hρ : 0 < ρ) :
    (‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) / ρ ≤
      ((1 + Real.pi) / ρ) * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by
  have h := chargeXY_norm_le d Q hQ
  calc (‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) / ρ
      ≤ ((1 + Real.pi) * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖))) / ρ :=
        div_le_div_of_nonneg_right h hρ.le
    _ = ((1 + Real.pi) / ρ) * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by ring

/-- The exponent condition of the absorption: `β + N + 1 ≤ K` forces `(β + N)/d - K ≤ -1/d`. -/
private theorem chargeExp_cond (d N K : ℕ) (hd : 0 < d) (β : ℤ) (hKβ : (β : ℝ) + N + 1 ≤ K) :
    (β : ℝ) / d - K + (N : ℝ) / d ≤ -(1 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hKd : (K : ℝ) ≤ K * d := by nlinarith
  have key : (β : ℝ) / d - K + (N : ℝ) / d = ((β : ℝ) + N - K * d) / d := by
    field_simp
    ring
  rw [key, show -(1 / (d : ℝ)) = (-1) / d by ring]
  apply div_le_div_of_nonneg_right _ hd0.le
  linarith

/-- The `j`-tail and the power `x^{β/d} x^{-K}` term is absorbed into `x^{-N/d}`. -/
private theorem chargeTermII (d N K f : ℕ) (hd : 0 < d) (β : ℤ) (hKβ : (β : ℝ) + N + 1 ≤ K)
    (Cp G : ℝ) (hCp : 0 ≤ Cp) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (2 * G ^ (K + 1) * (K.factorial : ℝ) * (x ^ K)⁻¹)
        ≤ C * x ^ (-(N : ℝ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcond := chargeExp_cond d N K hd β hKβ
  obtain ⟨C0, hC0, hC0'⟩ := polypow_absorb ((β : ℝ) / d - K) f (e := (N : ℝ) / d) (δ := 1 / d)
    (by positivity) (by positivity) (by linarith [hcond])
  refine ⟨Cp * (2 * G ^ (K + 1) * (K.factorial : ℝ)) * C0, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hinv : (x ^ K)⁻¹ = x ^ (-(K : ℝ)) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  have hsplit : x ^ ((β : ℝ) / d) * x ^ (-(K : ℝ)) = x ^ ((β : ℝ) / d - K) := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have h1 := hC0' x hx
  rw [neg_div]
  calc Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (2 * G ^ (K + 1) * (K.factorial : ℝ) * (x ^ K)⁻¹)
      = (Cp * (2 * G ^ (K + 1) * (K.factorial : ℝ))) *
          (x ^ ((β : ℝ) / d - K) * (1 + Real.log x) ^ f) := by
        rw [hinv, ← hsplit]
        ring
    _ ≤ (Cp * (2 * G ^ (K + 1) * (K.factorial : ℝ))) * (C0 * x ^ (-((N : ℝ) / d))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Cp * (2 * G ^ (K + 1) * (K.factorial : ℝ)) * C0 * x ^ (-((N : ℝ) / d)) := by ring

/-- The exponent condition for the Taylor term: `(β - K + N)/d ≤ -1/d`. -/
private theorem chargeExp_cond3 (d N K : ℕ) (hd : 0 < d) (β : ℤ) (hKβ : (β : ℝ) + N + 1 ≤ K) :
    (β : ℝ) / d - (K : ℝ) / d + (N : ℝ) / d ≤ -(1 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (β : ℝ) / d - (K : ℝ) / d + (N : ℝ) / d = ((β : ℝ) + N - K) / d := by
    field_simp
    ring
  rw [key, show -(1 / (d : ℝ)) = (-1) / d by ring]
  apply div_le_div_of_nonneg_right _ hd0.le
  linarith

/-- The Taylor remainder term `x^{β/d}(1+log x)^f · θ^K` is absorbed into `x^{-N/d}`. -/
private theorem chargeTermIII (d N K f : ℕ) (hd : 0 < d) (β : ℤ) (hKβ : (β : ℝ) + N + 1 ≤ K)
    (Cp S cθ : ℝ) (hCp : 0 ≤ Cp) (hS : 0 ≤ S) (hc : 0 ≤ cθ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ θ : ℝ, 0 ≤ θ →
      θ ≤ cθ * (x ^ (-(1 : ℝ) / d) * (1 + Real.log x)) →
      Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (S * θ ^ K) ≤ C * x ^ (-(N : ℝ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcond := chargeExp_cond3 d N K hd β hKβ
  obtain ⟨C0, hC0, hC0'⟩ := polypow_absorb ((β : ℝ) / d - (K : ℝ) / d) (f + K) (e := (N : ℝ) / d)
    (δ := 1 / d) (by positivity) (by positivity) (by linarith [hcond])
  refine ⟨Cp * S * cθ ^ K * C0, by positivity, fun x hx θ hθ0 hθ => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx
    linarith
  have hθK : θ ^ K ≤ (cθ * (x ^ (-(1 : ℝ) / d) * (1 + Real.log x))) ^ K :=
    pow_le_pow_left₀ hθ0 hθ K
  have hXK : (x ^ (-(1 : ℝ) / d)) ^ K = x ^ (-(K : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hsplit : x ^ ((β : ℝ) / d) * x ^ (-(K : ℝ) / d) = x ^ ((β : ℝ) / d - (K : ℝ) / d) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hprod : (cθ * (x ^ (-(1 : ℝ) / d) * (1 + Real.log x))) ^ K =
      cθ ^ K * x ^ (-(K : ℝ) / d) * (1 + Real.log x) ^ K := by
    rw [mul_pow, mul_pow, hXK]
    ring
  have hL : 0 ≤ (1 + Real.log x) ^ f := pow_nonneg hlog _
  have hX0 : 0 ≤ x ^ ((β : ℝ) / d) := Real.rpow_nonneg hx0.le _
  have hpart := hC0' x hx
  rw [neg_div] at *
  calc Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (S * θ ^ K)
      ≤ Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (S * (cθ ^ K * x ^ (-(K : ℝ) / d) *
          (1 + Real.log x) ^ K)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hS
        rw [← hprod]
        exact hθK
    _ = (Cp * S * cθ ^ K) * (x ^ ((β : ℝ) / d - (K : ℝ) / d) * (1 + Real.log x) ^ (f + K)) := by
        rw [← hsplit, pow_add]
        ring
    _ ≤ (Cp * S * cθ ^ K) * (C0 * x ^ (-((N : ℝ) / d))) :=
        mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = Cp * S * cθ ^ K * C0 * x ^ (-((N : ℝ) / d)) := by ring

/-- The fringe-to-limit term `pre · 2 E G` with `E = A (1+R)^P e^{-cR}` is absorbed into `x^{-N/d}`,
uniformly in the anchor `R ∈ [x/8, 8x]`. -/
private theorem chargeTermI (d N f : ℕ) (β : ℤ) (Cp A G c P : ℝ) (hCp : 0 ≤ Cp) (hA : 0 ≤ A)
    (hG : 0 ≤ G) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ x R : ℝ, T ≤ x → x / 8 ≤ R → R ≤ 8 * x →
      Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (2 * (A * (1 + R) ^ P * Real.exp (-c * R)) * G)
        ≤ C * x ^ (-(N : ℝ) / d) := by
  obtain ⟨T, hT1, hT⟩ := expabsorb ((β : ℝ) / d + P) f (b := c / 8) (hb := by positivity)
    ((N : ℝ) / d)
  refine ⟨T, 2 * G * A * 9 ^ P * Cp * 2 ^ f, hT1, by positivity, fun x R hx hR1 hR2 => ?_⟩
  have hx1 : 1 ≤ x := le_trans hT1 hx
  have hx0 : 0 < x := by linarith
  have hE := chargeE_bound A c P R x hA hc hP hx1 hR1 hR2
  have hlog : 0 ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx1
    linarith
  have hX0 : 0 ≤ x ^ ((β : ℝ) / d) := Real.rpow_nonneg hx0.le _
  have hL0 : 0 ≤ (1 + Real.log x) ^ f := pow_nonneg hlog _
  have hpart := hT x hx
  rw [neg_div]
  calc Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) * (2 * (A * (1 + R) ^ P * Real.exp (-c * R)) * G)
      ≤ Cp * (x ^ ((β : ℝ) / d) * (1 + Real.log x) ^ f) *
          (2 * (A * 9 ^ P * x ^ P * Real.exp (-(c / 8) * x)) * G) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hG
        exact mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = (2 * G * A * 9 ^ P * Cp) * (x ^ ((β : ℝ) / d + P) * (1 + Real.log x) ^ f *
          Real.exp (-(c / 8) * x)) := by
        rw [Real.rpow_add hx0]
        ring
    _ ≤ (2 * G * A * 9 ^ P * Cp) * (2 ^ f * x ^ (-((N : ℝ) / d))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hpart
    _ = 2 * G * A * 9 ^ P * Cp * 2 ^ f * x ^ (-((N : ℝ) / d)) := by ring

/-- Lemma B per prefactor: the truncated Taylor sum of one prefactor differs from its bounded sum
by `O(‖Q‖^{-N/d})`, uniformly in `q`, `Q`, `w`. -/
private theorem chargeLemmaB_pi (d : ℕ) (hd : 0 < d) (N Mmax K : ℕ) (hN : 1 ≤ N)
    (hK : 2 * (N + Mmax) ≤ K) (π : ℤ × ℤ × ℕ × ℕ) (hπ : chargeShift d π ≤ Mmax)
    (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    {θ₀ α₀ r : ℝ} {upper : Bool} {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀)
    (hr : 16 * (d : ℝ) + 32 ≤ r) (hroom : IsOpen room) {B : ℝ} (hB : 1 ≤ B) (G : ℝ) (hG : 0 < G)
    (hgA : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => gn π j p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room})
    (hgb : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ chargeZ r → w ∈ room →
        ‖gn π j q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (q Q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → 1 ≤ ‖q‖ → ‖q‖ ≤ B → w ∈ room → Q ≠ 0 → 1 ≤ ‖Q‖ →
      ‖(chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
          (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              Q⁻¹ ^ j) -
        ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
          (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
            chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
              (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
                (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
          else 0)‖ ≤ Cb * ‖Q‖ ^ (-(N : ℝ) / d) := by
  obtain ⟨Cb, hCb0, hCb⟩ := chargeLemmaB_tail d hd N Mmax K hN hK π hπ gn hθ₀ hr hroom hB G hG hgA
    (fun j q hq ζ hζ w hw => hgb j q ζ w hq hζ hw)
  refine ⟨Cb, hCb0, fun q Q w hq hq1 hqB hw hQ hQ1 => ?_⟩
  have hcore := chargeLemmaB_core d hd N Mmax gn π hπ q Q w K hK
  have hweight : (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
      (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
          chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
            (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) * Q⁻¹ ^ j) =
      chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
        ∑ j ∈ Finset.range K, chargePower d (-1) Q ^ (d * j) *
          (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
            chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
              (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) := by
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [chargePower_neg_pow d hd Q j]
    ring
  have hlhs : (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
      (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
          chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
            (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) * Q⁻¹ ^ j) -
      ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0) = ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
          (if j < K ∧ i + k < K ∧ ¬ (d * j + i < K ∧ (chargeRegroup d π (d * j + i) k).2 0 +
              (chargeRegroup d π (d * j + i) k).2 1 < N) then
            chargeQFactor d π q * (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ (d * j + i) * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w)
          else 0) := by
    rw [hweight]
    exact hcore
  rw [hlhs]
  exact hCb q Q w hq hq1 hqB hw hQ hQ1


/-- The profile Taylor polynomial of order `M` of the infinite-anchor jets, as a function of the
five arguments. -/
private def chargeProf (M : ℕ)
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ) :
    ℤ × ℤ × ℕ × ℕ → ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ :=
  fun π j q ζ w => chargeProfileSum M (inf π j) q ζ w

/-- The moment coefficient of `X^I Y^k` read from the profile polynomial of order `I + k + 1`;
it does not depend on any truncation order. -/
private def chargeProfMoment (d : ℕ)
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (π : ℤ × ℤ × ℕ × ℕ) (I k : ℕ) (x : ℂ × ComplexSpace a) : ℂ :=
  chargeMomentCoeff d (chargeProf (I + k + 1) inf) π I k x

private theorem chargeTail_analyticAt (ζ : Fin 5 → ℂ) : AnalyticAt ℂ chargeTail ζ := by
  have h : chargeTail = fun ζ : Fin 5 → ℂ => fun i : Fin 3 => ζ (![2, 3, 4] i) := by
    funext ζ i
    fin_cases i <;> rfl
  rw [h]
  apply AnalyticAt.pi
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (![2, 3, 4] i)).analyticAt ζ

private theorem chargeProf_analytic {θ₀ α₀ r : ℝ} {upper : Bool} {room : Set (ComplexSpace a)}
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (hinf : ∀ π j α, AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => inf π j α p.1 p.2.1 p.2.2)
        (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room))
    (M : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => chargeProf M inf π j p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room} := by
  intro p hp
  obtain ⟨hq, hζ, hw⟩ := hp
  have hr : ‖p.2.1‖ < r := hζ.1
  have htail : ‖chargeTail p.2.1‖ < 2 * r := by
    have h1 : ‖chargeTail p.2.1‖ ≤ ‖p.2.1‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
      intro i
      fin_cases i
      · exact norm_le_pi_norm p.2.1 2
      · exact norm_le_pi_norm p.2.1 3
      · exact norm_le_pi_norm p.2.1 4
    linarith [norm_nonneg p.2.1]
  have hs1 : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2.1) p :=
    AnalyticAt.comp (g := fun z : (Fin 5 → ℂ) × ComplexSpace a => z.1)
      (f := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2) analyticAt_fst analyticAt_snd
  have hs2 : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2.2) p :=
    AnalyticAt.comp (g := fun z : (Fin 5 → ℂ) × ComplexSpace a => z.2)
      (f := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2) analyticAt_snd analyticAt_snd
  have hs3 : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => chargeTail p.2.1) p :=
    AnalyticAt.comp (g := chargeTail) (f := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2.1)
      (chargeTail_analyticAt p.2.1) hs1
  have hmap : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
      ((p.1, chargeTail p.2.1, p.2.2) : ℂ × (Fin 3 → ℂ) × ComplexSpace a)) p :=
    analyticAt_fst.prod (hs3.prod hs2)
  have hcoef : ∀ α : Fin 2 → ℕ, AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
      inf π j α p.1 (chargeTail p.2.1) p.2.2) p := by
    intro α
    have hmem : ((p.1, chargeTail p.2.1, p.2.2) : ℂ × (Fin 3 → ℂ) × ComplexSpace a) ∈
        additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room :=
      ⟨hq, mem_ball_zero_iff.mpr htail, hw⟩
    exact AnalyticAt.comp (g := fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => inf π j α p.1 p.2.1 p.2.2)
      (f := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        ((p.1, chargeTail p.2.1, p.2.2) : ℂ × (Fin 3 → ℂ) × ComplexSpace a))
      (hinf π j α _ hmem) hmap
  have hc : ∀ c : Fin 5, AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2.1 c) p :=
    fun c => AnalyticAt.comp (g := fun z : Fin 5 → ℂ => z c)
      (f := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.2.1)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) c).analyticAt _) hs1
  show AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
    ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (M - i),
      inf π j ![i, k] p.1 (chargeTail p.2.1) p.2.2 * p.2.1 0 ^ i * p.2.1 1 ^ k) p
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((hcoef _).mul ((hc 0).pow i)).mul ((hc 1).pow k)

/-- The profile polynomials are Gevrey bounded on the small-argument domain: the fringe bound
and the profile approximation at the anchor `cap ‖q‖ / 2`. -/
private theorem chargeProf_bound {θ₀ α₀ r cap : ℝ} {d : ℕ} {upper : Bool} {room : Set (ComplexSpace a)}
    (hθ₀ : 1 ≤ θ₀) (hcap : 8 < cap)
    (fr : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (g : ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (G1 G2 C : ℝ) (hG1 : 0 < G1) (hG2 : 0 < G2) (hC : 0 < C) (M : ℕ)
    (hgev : ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
            ‖fr j R q ζ w‖ ≤ G1 ^ (j + 1) * (j.factorial : ℝ))
    (hanc : ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fr j R q ζ w - g j q ζ w‖ ≤
          C * G2 ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ M + R⁻¹ ^ M)) :
    ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ chargeZ r → w ∈ room →
        ‖g j q ζ w‖ ≤ ((1 + C * (r ^ M + 1)) * (G1 + G2)) ^ (j + 1) * (j.factorial : ℝ) := by
  intro j q ζ w hq hζ hw
  have hq1 : 1 < ‖q‖ := by
    have := Complex.re_le_norm q
    have := hq.1
    linarith
  have hζr : ‖ζ‖ < r := hζ.1
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hζr
  set R : ℝ := cap * ‖q‖ / 2 with hRdef
  have hR4 : 4 < R := by rw [hRdef]; nlinarith
  have hqR : ‖q‖ < 2 * R := by rw [hRdef]; nlinarith
  have hζ0 : ‖ζ 0‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ.2.le
  have hrat : ‖ζ 0‖ ^ d * R < cap * ‖q‖ := by
    have hR0 : 0 < R := by linarith
    calc ‖ζ 0‖ ^ d * R ≤ 1 * R := mul_le_mul_of_nonneg_right hζ0 hR0.le
      _ < cap * ‖q‖ := by rw [hRdef]; nlinarith
  have hζ2 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := mem_ball_zero_iff.mpr (by linarith)
  have hζ1 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r := mem_ball_zero_iff.mpr hζr
  have h1 := hgev j R q ζ w hq hqR hζ2 hw hrat
  have h2 := hanc j R q ζ w hq hqR hζ1 hw hrat
  have hmax : max ‖ζ 0‖ ‖ζ 1‖ ^ M ≤ r ^ M := by
    apply pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _))
    exact max_le ((norm_le_pi_norm ζ 0).trans hζr.le) ((norm_le_pi_norm ζ 1).trans hζr.le)
  have hRinv : R⁻¹ ^ M ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith))
    (inv_le_one_of_one_le₀ (by linarith))
  have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hGs1 : G1 ^ (j + 1) ≤ (G1 + G2) ^ (j + 1) := pow_le_pow_left₀ hG1.le (by linarith) _
  have hGs2 : G2 ^ (j + 1) ≤ (G1 + G2) ^ (j + 1) := pow_le_pow_left₀ hG2.le (by linarith) _
  have hA1 : 1 ≤ 1 + C * (r ^ M + 1) := by
    have : 0 ≤ C * (r ^ M + 1) := mul_nonneg hC.le (by positivity)
    linarith
  have hApow : (1 + C * (r ^ M + 1)) ≤ (1 + C * (r ^ M + 1)) ^ (j + 1) :=
    le_self_pow₀ hA1 (Nat.succ_ne_zero j)
  have hGG : 0 ≤ (G1 + G2) ^ (j + 1) := by positivity
  calc ‖g j q ζ w‖ = ‖fr j R q ζ w - (fr j R q ζ w - g j q ζ w)‖ := by congr 1; ring
    _ ≤ ‖fr j R q ζ w‖ + ‖fr j R q ζ w - g j q ζ w‖ := norm_sub_le _ _
    _ ≤ G1 ^ (j + 1) * (j.factorial : ℝ) +
          C * G2 ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ M + R⁻¹ ^ M) :=
        add_le_add h1 h2
    _ ≤ (G1 + G2) ^ (j + 1) * (j.factorial : ℝ) +
          C * (G1 + G2) ^ (j + 1) * (j.factorial : ℝ) * (r ^ M + 1) := by
        gcongr
    _ = (1 + C * (r ^ M + 1)) * (G1 + G2) ^ (j + 1) * (j.factorial : ℝ) := by ring
    _ ≤ (1 + C * (r ^ M + 1)) ^ (j + 1) * (G1 + G2) ^ (j + 1) * (j.factorial : ℝ) := by
        gcongr
    _ = ((1 + C * (r ^ M + 1)) * (G1 + G2)) ^ (j + 1) * (j.factorial : ℝ) := by
        rw [mul_pow]

/-- Analyticity of the Taylor coefficients in the parameters, without a bound. -/
private theorem chargeParamTaylor_coeff_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {f : E → ℂ → ℂ} (hf : AnalyticOnNhd ℂ (fun p : E × ℂ => f p.1 p.2) (U ×ˢ ball 0 r)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv k (f x) 0 / (k.factorial : ℂ)) U := by
  let g : E × ℂ → ℂ := fun p => f p.1 p.2
  have hS : IsOpen (U ×ˢ ball (0 : ℂ) r) := hU.prod isOpen_ball
  have hparts := paramTaylorPartial_analytic hS hf
  have hcoef : AnalyticOnNhd ℂ (fun x : E => paramTaylorPartial k g (x, 0)) U :=
    AnalyticOnNhd.comp₂ (hparts k) analyticOnNhd_id analyticOnNhd_const
      (fun x hx => ⟨hx, mem_ball_self hr⟩)
  have hcoef' := hcoef.div_const (c := (k.factorial : ℂ))
  apply hcoef'.congr hU
  intro x hx
  have hjet := paramTaylorPartial_slice hS hf k (x, 0) ⟨hx, mem_ball_self hr⟩
  simpa [g] using congrArg (fun z : ℂ => z / (k.factorial : ℂ)) hjet

/-- The two-variable Taylor coefficients are linear. -/
private theorem chargeTaylorCoeff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    {F1 F2 : E → ℂ → ℂ → ℂ}
    (hF1 : AnalyticOnNhd ℂ (fun p : (E × ℂ) × ℂ => F1 p.1.1 p.2 p.1.2)
      ((U ×ˢ ball (0 : ℂ) ρ) ×ˢ ball (0 : ℂ) ρ))
    (hF2 : AnalyticOnNhd ℂ (fun p : (E × ℂ) × ℂ => F2 p.1.1 p.2 p.1.2)
      ((U ×ˢ ball (0 : ℂ) ρ) ×ˢ ball (0 : ℂ) ρ))
    (k l : ℕ) {x : E} (hx : x ∈ U) :
    chargeTaylorCoeff (fun x s t => F1 x s t - F2 x s t) k l x =
      chargeTaylorCoeff F1 k l x - chargeTaylorCoeff F2 k l x := by
  have hslice : ∀ {F : E → ℂ → ℂ → ℂ}, AnalyticOnNhd ℂ (fun p : (E × ℂ) × ℂ => F p.1.1 p.2 p.1.2)
      ((U ×ˢ ball (0 : ℂ) ρ) ×ˢ ball (0 : ℂ) ρ) → ∀ t ∈ ball (0 : ℂ) ρ,
      AnalyticAt ℂ (fun s => F x s t) 0 := by
    intro F hF t ht
    have hmem : ((x, t), (0 : ℂ)) ∈ (U ×ˢ ball (0 : ℂ) ρ) ×ˢ ball (0 : ℂ) ρ :=
      ⟨⟨hx, ht⟩, mem_ball_self hρ⟩
    have hmap : AnalyticAt ℂ (fun s : ℂ => ((x, t), s)) (0 : ℂ) :=
      analyticAt_const.prod analyticAt_id
    exact (hF _ hmem).comp hmap
  have hcoef : ∀ {F : E → ℂ → ℂ → ℂ}, AnalyticOnNhd ℂ (fun p : (E × ℂ) × ℂ => F p.1.1 p.2 p.1.2)
      ((U ×ˢ ball (0 : ℂ) ρ) ×ˢ ball (0 : ℂ) ρ) →
      AnalyticAt ℂ (fun t => iteratedDeriv k (fun s => F x s t) 0 / (k.factorial : ℂ)) 0 := by
    intro F hF
    have h1 := chargeParamTaylor_coeff_analytic (E := E × ℂ) (f := fun p s => F p.1 s p.2)
      (hU.prod isOpen_ball) hρ hF k
    have hmem : (x, (0 : ℂ)) ∈ U ×ˢ ball (0 : ℂ) ρ := ⟨hx, mem_ball_self hρ⟩
    have hmap : AnalyticAt ℂ (fun t : ℂ => (x, t)) (0 : ℂ) := analyticAt_const.prod analyticAt_id
    exact (h1 _ hmem).comp hmap
  unfold chargeTaylorCoeff
  have heq : (fun t => iteratedDeriv k (fun s => F1 x s t - F2 x s t) 0 / (k.factorial : ℂ)) =ᶠ[nhds 0]
      (fun t => iteratedDeriv k (fun s => F1 x s t) 0 / (k.factorial : ℂ) -
        iteratedDeriv k (fun s => F2 x s t) 0 / (k.factorial : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht
    rw [iteratedDeriv_fun_sub (hslice hF1 t ht).contDiffAt (hslice hF2 t ht).contDiffAt, sub_div]
  rw [(heq.iteratedDeriv l).eq_of_nhds,
    iteratedDeriv_fun_sub (hcoef hF1).contDiffAt (hcoef hF2).contDiffAt, sub_div]

/-- An element whose norm is at most `E δ` for all small `δ > 0` is zero. -/
private theorem eq_zero_of_norm_le_mul_small {D : ℂ} {E δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ‖D‖ ≤ E * δ) : D = 0 := by
  by_contra hD
  have hpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hE : 0 ≤ E := by
    have := h δ₁ hδ₁ le_rfl
    by_contra hE
    have hE' : E < 0 := lt_of_not_ge hE
    nlinarith [norm_nonneg D]
  set δ := min δ₁ (‖D‖ / (2 * (E + 1))) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by positivity)
  have h1 := h δ hδ0 (min_le_left _ _)
  have h2 : δ ≤ ‖D‖ / (2 * (E + 1)) := min_le_right _ _
  have h3 : E * δ ≤ E * (‖D‖ / (2 * (E + 1))) := mul_le_mul_of_nonneg_left h2 hE
  have h4 : E * (‖D‖ / (2 * (E + 1))) < ‖D‖ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith



/-- Two profile polynomials of orders `M ≤ M'` differ by `O(μ^M)` where both profile ratios are
below `μ ≤ 1`: both approximate the fringe at the anchor `cap ‖q‖ / (2 μ^d)`. -/
private theorem chargeProf_diff_small {d : ℕ} (hd : 0 < d) {θ₀ α₀ r cap : ℝ} {upper : Bool}
    {room : Set (ComplexSpace a)} (hcap : 8 < cap)
    (fr : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (g : ℕ → ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (G : ℝ) (hG : 0 < G) (C : ℕ → ℝ) (hC : ∀ M, 0 < C M)
    (hanc : ∀ (M j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fr j R q ζ w - g M j q ζ w‖ ≤
          C M * G ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ M + R⁻¹ ^ M))
    (j M M' : ℕ) (hMM : M ≤ M') (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hq1 : 1 ≤ ‖q‖) (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r)
    (hw : w ∈ room) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hz0 : ‖ζ 0‖ ≤ μ) (hz1 : ‖ζ 1‖ ≤ μ) :
    ‖g M' j q ζ w - g M j q ζ w‖ ≤
      2 * (C M + C M') * G ^ (j + 1) * (j.factorial : ℝ) * μ ^ M := by
  have hμd0 : 0 < μ ^ d := pow_pos hμ0 d
  have hμd1 : μ ^ d ≤ 1 := pow_le_one₀ hμ0.le hμ1
  have hμdμ : μ ^ d ≤ μ := pow_le_of_le_one hμ0.le hμ1 hd.ne'
  have hy0 : 0 < ‖q‖ := by linarith
  have hcq : 8 ≤ cap * ‖q‖ := by
    have := mul_le_mul_of_nonneg_left hq1 (by linarith : (0 : ℝ) ≤ cap)
    linarith
  set R : ℝ := cap * ‖q‖ / (2 * μ ^ d) with hRdef
  have hR0 : 0 < R := by positivity
  have h2R : 2 * R = cap * ‖q‖ / μ ^ d := by
    rw [hRdef]
    field_simp
  have hqR : ‖q‖ < 2 * R := by
    rw [h2R, lt_div_iff₀ hμd0]
    have h1 : ‖q‖ * μ ^ d ≤ ‖q‖ := mul_le_of_le_one_right hy0.le hμd1
    have h2 : ‖q‖ < cap * ‖q‖ := by
      have := mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < cap) hy0
      linarith
    linarith
  have hrat : ‖ζ 0‖ ^ d * R < cap * ‖q‖ := by
    have h1 : ‖ζ 0‖ ^ d ≤ μ ^ d := pow_le_pow_left₀ (norm_nonneg _) hz0 d
    have h2 : μ ^ d * R = cap * ‖q‖ / 2 := by
      rw [hRdef]
      field_simp
    calc ‖ζ 0‖ ^ d * R ≤ μ ^ d * R := mul_le_mul_of_nonneg_right h1 hR0.le
      _ = cap * ‖q‖ / 2 := h2
      _ < cap * ‖q‖ := by linarith
  have hRinv : R⁻¹ ≤ μ := by
    have h1 : R⁻¹ = 2 * μ ^ d / (cap * ‖q‖) := by
      rw [hRdef]
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    have h3 : μ * 8 ≤ μ * (cap * ‖q‖) := mul_le_mul_of_nonneg_left hcq hμ0.le
    linarith
  have hmax : max ‖ζ 0‖ ‖ζ 1‖ ≤ μ := max_le hz0 hz1
  have hpow : ∀ L' : ℕ, M ≤ L' → max ‖ζ 0‖ ‖ζ 1‖ ^ L' + R⁻¹ ^ L' ≤ 2 * μ ^ M := by
    intro L' hL'
    have h1 : max ‖ζ 0‖ ‖ζ 1‖ ^ L' ≤ μ ^ L' :=
      pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax L'
    have h2 : R⁻¹ ^ L' ≤ μ ^ L' := pow_le_pow_left₀ (inv_nonneg.mpr hR0.le) hRinv L'
    have h3 : μ ^ L' ≤ μ ^ M := pow_le_pow_of_le_one hμ0.le hμ1 hL'
    linarith
  have e1 := hanc M' j R q ζ w hq hqR hζ hw hrat
  have e2 := hanc M j R q ζ w hq hqR hζ hw hrat
  have hp1 := hpow M' hMM
  have hp2 := hpow M le_rfl
  have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hGj : 0 ≤ G ^ (j + 1) := by positivity
  have hc1 : 0 ≤ C M * G ^ (j + 1) * (j.factorial : ℝ) := by
    have := hC M
    positivity
  have hc2 : 0 ≤ C M' * G ^ (j + 1) * (j.factorial : ℝ) := by
    have := hC M'
    positivity
  have e1' := e1.trans (mul_le_mul_of_nonneg_left hp1 hc2)
  have e2' := e2.trans (mul_le_mul_of_nonneg_left hp2 hc1)
  calc ‖g M' j q ζ w - g M j q ζ w‖
      = ‖(fr j R q ζ w - g M j q ζ w) - (fr j R q ζ w - g M' j q ζ w)‖ := by congr 1; ring
    _ ≤ ‖fr j R q ζ w - g M j q ζ w‖ + ‖fr j R q ζ w - g M' j q ζ w‖ := norm_sub_le _ _
    _ ≤ C M * G ^ (j + 1) * (j.factorial : ℝ) * (2 * μ ^ M) +
          C M' * G ^ (j + 1) * (j.factorial : ℝ) * (2 * μ ^ M) := add_le_add e2' e1'
    _ = 2 * (C M + C M') * G ^ (j + 1) * (j.factorial : ℝ) * μ ^ M := by ring

/-- The Taylor coefficient of order `(i, l)` in `(s, t)` of the profile polynomial does not depend
on the profile order `M > i + l`. -/
private theorem chargeProf_coeff_stable (d : ℕ) (hd : 0 < d) {θ₀ α₀ r cap : ℝ} {upper : Bool}
    {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀) (hr : 16 * (d : ℝ) + 32 ≤ r) (hcap : 8 < cap)
    (hroom : IsOpen room)
    (fr : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (hinf : ∀ π j α, AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => inf π j α p.1 p.2.1 p.2.2)
        (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room))
    (π : ℤ × ℤ × ℕ × ℕ) (G : ℝ) (hG : 0 < G) (C : ℕ → ℝ) (hC : ∀ M, 0 < C M)
    (hanc : ∀ (M j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fr j R q ζ w - chargeProf M inf π j q ζ w‖ ≤
          C M * G ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ M + R⁻¹ ^ M))
    (j M M' : ℕ) (hMM : M ≤ M') (i l : ℕ) (hil : i + l < M) (x : ℂ × ComplexSpace a)
    (hxq : x.1 ∈ additiveInnerRoom θ₀ α₀ upper) (hxw : x.2 ∈ room) :
    chargeTaylorCoeff (chargeTaylorFun d (chargeProf M' inf) π j) i l x =
      chargeTaylorCoeff (chargeTaylorFun d (chargeProf M inf) π j) i l x := by
  have hq1 : 1 ≤ ‖x.1‖ := by
    have := Complex.re_le_norm x.1
    have := hxq.1
    linarith
  set B0 : ℝ := ‖x.1‖ + 1 with hB0def
  have hB0 : 1 ≤ B0 := by linarith
  set Kq : ℝ := (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) with hKqdef
  have hKq1 : 1 ≤ Kq := by
    have h1 : 0 ≤ B0 ^ ((1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
    have h2 := Real.log_nonneg hB0
    have h3 := Real.pi_pos
    have h4 : 1 ≤ 1 + B0 ^ ((1 : ℝ) / d) := by linarith
    have h5 : 1 ≤ 1 + (Real.log B0 + Real.pi) := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h4 h5 (by norm_num) (by linarith)
  have hU := chargeUpper_isOpen θ₀ α₀ upper hroom B0
  have hxU : x ∈ chargeUpper θ₀ α₀ upper room B0 := ⟨hxq, by linarith, hxw⟩
  set L : ℝ := 2 * (C M + C M') * G ^ (j + 1) * (j.factorial : ℝ) * Kq ^ M with hLdef
  have hCM := hC M
  have hCM' := hC M'
  have hL0 : 0 ≤ L := by positivity
  apply sub_eq_zero.mp
  refine eq_zero_of_norm_le_mul_small (E := L) (δ₁ := 1 / (2 * Kq)) (by positivity) ?_
  intro δ hδ hδ1
  have hδK : δ * Kq ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hδ1 (by linarith : (0 : ℝ) ≤ Kq)
    rw [show 1 / (2 * Kq) * Kq = 1 / 2 by field_simp] at this
    exact this
  have hδ1' : δ ≤ 1 := by
    have : δ ≤ δ * Kq := le_mul_of_one_le_right hδ.le hKq1
    linarith
  have hA1 := chargeZeta_taylor_analytic d hd hθ₀ hB0 hδ hr hδK (chargeProf M' inf π j)
      (chargeProf_analytic inf hinf M' π j)
  have hA2 := chargeZeta_taylor_analytic d hd hθ₀ hB0 hδ hr hδK (chargeProf M inf π j)
      (chargeProf_analytic inf hinf M π j)
  have hbound : ∀ y ∈ chargeUpper θ₀ α₀ upper room B0, ∀ s ∈ ball (0 : ℂ) δ,
      ∀ t ∈ ball (0 : ℂ) δ,
        ‖chargeProf M' inf π j y.1 (chargeZeta d y.1 s t) y.2 -
          chargeProf M inf π j y.1 (chargeZeta d y.1 s t) y.2‖ ≤ L * δ ^ M := by
    intro y hy s hs t ht
    obtain ⟨hyq, hyB, hyw⟩ := hy
    have hy1 : 1 ≤ ‖y.1‖ := by
      have := Complex.re_le_norm y.1
      have := hyq.1
      linarith
    have hs' : ‖s‖ ≤ δ := (mem_ball_zero_iff.mp hs).le
    have ht' : ‖t‖ ≤ δ := (mem_ball_zero_iff.mp ht).le
    obtain ⟨hc0, hc1, -, -⟩ := chargeZeta_comp_le d hB0 hδ.le y.1 s t hy1 hyB.le hs' ht'
    have hζZ := chargeZeta_mem d hd hr hB0 hδ.le y.1 s t hy1 hyB.le hs' ht' hδK
    have hζb : chargeZeta d y.1 s t ∈ Metric.ball (0 : Fin 5 → ℂ) r :=
      mem_ball_zero_iff.mpr hζZ.1
    have hμ0 : 0 < δ * Kq := by positivity
    have hμ1 : δ * Kq ≤ 1 := by linarith
    have hd' := chargeProf_diff_small hd hcap fr (fun M j q ζ w => chargeProf M inf π j q ζ w)
      G hG C hC hanc j M M' hMM y.1 (chargeZeta d y.1 s t) y.2 hyq hy1 hζb hyw hμ0 hμ1 hc0 hc1
    calc _ ≤ 2 * (C M + C M') * G ^ (j + 1) * (j.factorial : ℝ) * (δ * Kq) ^ M := hd'
      _ = L * δ ^ M := by rw [hLdef, mul_pow]; ring
  obtain ⟨-, c2, -⟩ := chargeTaylor2
    (F := fun x s t => chargeTaylorFun d (chargeProf M' inf) π j x s t -
      chargeTaylorFun d (chargeProf M inf) π j x s t) hU hδ
    (fun p hp => (hA1 p hp).sub (hA2 p hp)) hbound
  have hlin := chargeTaylorCoeff_sub (F1 := chargeTaylorFun d (chargeProf M' inf) π j)
    (F2 := chargeTaylorFun d (chargeProf M inf) π j) hU hδ hA1 hA2 i l hxU
  have hc := c2 i l x hxU
  rw [hlin] at hc
  have hsplit : δ ^ M = δ ^ i * δ ^ l * δ ^ (M - i - l) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hδe : δ ^ (M - i - l) ≤ δ := by
    have : M - i - l ≠ 0 := by omega
    exact pow_le_of_le_one hδ.le hδ1' this
  have hδi : δ ^ i ≠ 0 := pow_ne_zero _ hδ.ne'
  have hδl : δ ^ l ≠ 0 := pow_ne_zero _ hδ.ne'
  calc _ ≤ L * δ ^ M / δ ^ i / δ ^ l := hc
    _ = L * δ ^ (M - i - l) := by
        rw [hsplit]
        field_simp
    _ ≤ L * δ := mul_le_mul_of_nonneg_left hδe hL0

/-- The ratio identity `‖(q/Q)^{1/d}‖^d = ‖q‖/‖Q‖`. -/
private theorem norm_chargeArguments_zero_pow (d : ℕ) (hd : 0 < d) (q Q : ℂ) :
    ‖chargeArguments d q Q 0‖ ^ d = ‖q‖ * ‖Q‖⁻¹ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  show ‖chargePower d 1 q * chargePower d (-1) Q‖ ^ d = _
  rw [norm_mul, norm_chargePower_pos, norm_chargePower_neg, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
  rw [show (1 : ℝ) / d * d = 1 by field_simp, show -(1 : ℝ) / d * d = -1 by field_simp,
    Real.rpow_one, Real.rpow_neg_one]

/-- The two profile ratios at the actual arguments are `O(‖Q‖^{-1/d} (1 + log ‖Q‖))`. -/
private theorem chargeArguments_profile_le (d : ℕ) {B0 : ℝ} (hB0 : 1 ≤ B0) (q Q : ℂ)
    (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B0) (hQ : 1 ≤ ‖Q‖) :
    max ‖chargeArguments d q Q 0‖ ‖chargeArguments d q Q 1‖ ≤
      ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) * (1 + Real.pi) *
        (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by
  have hXY := chargeXY_norm_le d Q hQ
  have hσ : 0 ≤ ‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖ := by positivity
  rw [chargeArguments_eq_zeta]
  obtain ⟨h0, h1, -, -⟩ := chargeZeta_comp_le d hB0 hσ q _ _ hq1 hqB
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hK0 : 0 ≤ (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ B0 by linarith) ((1 : ℝ) / d)
    have := Real.log_nonneg hB0
    have := Real.pi_pos
    positivity
  have h2 : (‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) *
      ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) ≤
      ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) * (1 + Real.pi) *
        (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by
    calc _ ≤ ((1 + Real.pi) * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖))) *
          ((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) :=
          mul_le_mul_of_nonneg_right hXY hK0
      _ = _ := by ring
  exact max_le (h0.trans h2) (h1.trans h2)

/-- `x⁻¹ ≤ x^{-1/d} (1 + log x)` for `x ≥ 1`. -/
private theorem inv_le_chargeScale (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 1 ≤ x) :
    x⁻¹ ≤ x ^ (-(1 : ℝ) / d) * (1 + Real.log x) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : x⁻¹ = x ^ (-(1 : ℝ)) := (Real.rpow_neg_one x).symm
  have hexp : -(1 : ℝ) ≤ -(1 : ℝ) / d := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ hd1 (by positivity)
  have h2 : x ^ (-(1 : ℝ)) ≤ x ^ (-(1 : ℝ) / d) := Real.rpow_le_rpow_of_exponent_le hx hexp
  have h3 : x ^ (-(1 : ℝ) / d) ≤ x ^ (-(1 : ℝ) / d) * (1 + Real.log x) :=
    le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _)
      (by linarith [Real.log_nonneg hx])
  rw [h1]
  exact h2.trans h3

/-- The profile error at the actual arguments and an anchor `R ≥ ‖Q‖ / 8`: both profile ratios
and `R⁻¹` are below `θ' = O(‖Q‖^{-1/d} (1 + log ‖Q‖))`. -/
private theorem chargeProfileError_le (d : ℕ) (hd : 0 < d) {B0 : ℝ} (hB0 : 1 ≤ B0) (q Q : ℂ) (R : ℝ)
    (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B0) (hQ : 1 ≤ ‖Q‖) (hR : ‖Q‖ ≤ 8 * R) (K : ℕ) :
    ∃ θ' : ℝ, 0 ≤ θ' ∧
      θ' ≤ (((1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi))) * (1 + Real.pi) + 8) *
        (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ∧
      max ‖chargeArguments d q Q 0‖ ‖chargeArguments d q Q 1‖ ^ K + R⁻¹ ^ K ≤ 2 * θ' ^ K := by
  have hQ0 : 0 < ‖Q‖ := by linarith
  have hR0 : 0 < R := by linarith
  set ε : ℝ := ‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖) with hεdef
  have hLnn : 0 ≤ 1 + Real.log ‖Q‖ := by
    have := Real.log_nonneg hQ
    linarith
  have hε0 : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg hQ0.le _) hLnn
  set Kq : ℝ := (1 + B0 ^ ((1 : ℝ) / d)) * (1 + (Real.log B0 + Real.pi)) with hKqdef
  have hKq0 : 0 ≤ Kq * (1 + Real.pi) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ B0 by linarith) ((1 : ℝ) / d)
    have := Real.log_nonneg hB0
    have := Real.pi_pos
    positivity
  set m : ℝ := max ‖chargeArguments d q Q 0‖ ‖chargeArguments d q Q 1‖ with hmdef
  have hm0 : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  have hm : m ≤ Kq * (1 + Real.pi) * ε := chargeArguments_profile_le d hB0 q Q hq1 hqB hQ
  have hRi : R⁻¹ ≤ 8 * ε := by
    have h8 : R⁻¹ ≤ 8 * ‖Q‖⁻¹ := by
      rw [inv_le_comm₀ hR0 (by positivity), mul_inv, inv_inv]
      linarith
    have := inv_le_chargeScale d hd ‖Q‖ hQ
    linarith
  refine ⟨max m R⁻¹, le_max_of_le_left hm0, max_le ?_ ?_, ?_⟩
  · have : 0 ≤ 8 * ε := by positivity
    nlinarith
  · have : 0 ≤ Kq * (1 + Real.pi) * ε := mul_nonneg hKq0 hε0
    nlinarith
  · have hm1 : m ^ K ≤ max m R⁻¹ ^ K := pow_le_pow_left₀ hm0 (le_max_left _ _) K
    have hm2 : R⁻¹ ^ K ≤ max m R⁻¹ ^ K :=
      pow_le_pow_left₀ (inv_nonneg.mpr hR0.le) (le_max_right _ _) K
    linarith

/-- Lemma A per prefactor with the profile approximation: the fringe sum of one prefactor minus
the truncated Taylor sum of its profile polynomials is `O(‖Q‖^{-N/d})`, uniformly in `q`, `Q`,
`w`, the anchor `R` and the order `J`. -/
private theorem chargeEstimate_pi (d : ℕ) (hd : 0 < d) (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (K : ℕ)
    (hKβ : (π.2.1 : ℝ) + N + 1 ≤ K)
    (gn : ℤ × ℤ × ℕ × ℕ → ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (frπ : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    {θ₀ α₀ r cap : ℝ} {upper : Bool} {room : Set (ComplexSpace a)} (hθ₀ : 1 ≤ θ₀)
    (hr : 16 * (d : ℝ) + 32 ≤ r) (hcap : 8 < cap) (hroom : IsOpen room) {B : ℝ} (hB : 1 ≤ B)
    (G A : ℝ) (hG : 0 < G) (hA : 0 ≤ A)
    (hgA : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => gn π j p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ p.2.1 ∈ chargeZ r ∧ p.2.2 ∈ room})
    (hgb : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ chargeZ r → w ∈ room →
        ‖gn π j q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (hlim : ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ → ‖frπ j R q ζ w - gn π j q ζ w‖ ≤
        A * G ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ K + R⁻¹ ^ K)) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ (q Q : ℂ) (w : ComplexSpace a) (R : ℝ) (J : ℕ),
      q ∈ additiveInnerRoom θ₀ α₀ upper → 1 ≤ ‖q‖ → ‖q‖ ≤ B → w ∈ room → Q ≠ 0 → T < ‖Q‖ →
      ‖Q‖ ≤ 8 * R → R ≤ 8 * ‖Q‖ → G * (J : ℝ) ≤ ‖Q‖ / 2 → K ≤ J →
      ‖(chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
          (∑ j ∈ Finset.range J, frπ j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
        (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
          (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              Q⁻¹ ^ j)‖ ≤ C * ‖Q‖ ^ (-(N : ℝ) / d) := by
  obtain ⟨Cp, hCp0, hCp⟩ := chargePrefactor_norm_le d hd π hB
  have hden : 0 < (1 + (B + 1) ^ ((1 : ℝ) / d)) * (1 + (Real.log (B + 1) + Real.pi)) := by
    have h1 : 0 ≤ (B + 1) ^ ((1 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ B + 1 by linarith)
    have h3 := Real.pi_pos
    exact mul_pos (by linarith) (by linarith)
  set ρ := chargeRadius d r (B + 1) with hρdef
  have hρpos : 0 < ρ := by
    rw [hρdef]
    unfold chargeRadius
    exact div_pos (by norm_num) hden
  have hρK : ρ * ((1 + (B + 1) ^ ((1 : ℝ) / d)) * (1 + (Real.log (B + 1) + Real.pi))) = 1 / 2 := by
    rw [hρdef]
    unfold chargeRadius
    rw [div_mul_cancel₀ _ hden.ne']
  set Kq : ℝ := (1 + (B + 1) ^ ((1 : ℝ) / d)) * (1 + (Real.log (B + 1) + Real.pi)) with hKqdef
  set S : ℝ := ∑ j ∈ Finset.range K, 2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ))
    with hSdef
  have hS0 : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro j _
    have : 0 ≤ G ^ (j + 1) * (j.factorial : ℝ) := by positivity
    positivity
  have hpi0 := Real.pi_pos
  obtain ⟨CI, hCI0, hI⟩ := chargeTermIII d N K π.2.2.2 hd π.2.1 hKβ Cp (4 * A * G)
    (Kq * (1 + Real.pi) + 8) hCp0 (by positivity) (by positivity)
  obtain ⟨CII, hCII0, hII⟩ := chargeTermII d N K π.2.2.2 hd π.2.1 hKβ Cp G hCp0 hG.le
  obtain ⟨CIII, hCIII0, hIII⟩ := chargeTermIII d N K π.2.2.2 hd π.2.1 hKβ Cp S ((1 + Real.pi) / ρ)
    hCp0 hS0 (by positivity)
  obtain ⟨Tdec, hTdec1, hTdec⟩ := charge_decay d hd (σ := ρ / 4) (by positivity)
  refine ⟨CI + CII + CIII, max Tdec (4 * B + 8), by positivity,
    fun q Q w R J hq hq1 hqB hw hQ hT hR1 hR2 hGJ hKJ => ?_⟩
  have hTdec' : Tdec < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hB4 : 4 * B + 8 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  have hx12 : 12 ≤ ‖Q‖ := by linarith
  have hx1 : 1 ≤ ‖Q‖ := by linarith
  have hQ0 : 0 < ‖Q‖ := by linarith
  have hR0 : 0 < R := by linarith
  have hqR : ‖q‖ < 2 * R := by linarith
  -- the charge arguments lie in the small-argument domain
  have hKball : ρ / 4 * Kq ≤ 1 / 2 := by
    rw [show ρ / 4 * Kq = (ρ * Kq) / 4 by ring, hρK]
    norm_num
  have hζ : chargeArguments d q Q ∈ chargeZ r :=
    chargeArguments_mem d hd hr (show 1 ≤ B + 1 by linarith) (by positivity) hKball
      hTdec q Q hq1 (by linarith) hTdec'
  have hζb : chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) r := mem_ball_zero_iff.mpr hζ.1
  have hrat : ‖chargeArguments d q Q 0‖ ^ d * R < cap * ‖q‖ := by
    rw [norm_chargeArguments_zero_pow d hd q Q]
    have h8 : ‖Q‖⁻¹ * R ≤ 8 := by
      rw [inv_mul_le_iff₀ hQ0]
      linarith
    calc ‖q‖ * ‖Q‖⁻¹ * R = ‖q‖ * (‖Q‖⁻¹ * R) := by ring
      _ ≤ ‖q‖ * 8 := mul_le_mul_of_nonneg_left h8 (norm_nonneg _)
      _ < cap * ‖q‖ := by nlinarith
  obtain ⟨hX, hXY⟩ := hTdec Q hTdec'
  have hYρ : ‖chargePower d (-1) Q * Complex.log Q‖ ≤ ρ / 4 := by
    rw [norm_mul]
    calc ‖chargePower d (-1) Q‖ * ‖Complex.log Q‖
        ≤ ‖chargePower d (-1) Q‖ * (|Real.log ‖Q‖| + Real.pi) :=
          mul_le_mul_of_nonneg_left (norm_complex_log_le Q) (norm_nonneg _)
      _ ≤ ρ / 4 := hXY
  have hXball : chargePower d (-1) Q ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
    rw [mem_ball_zero_iff]
    linarith [hX]
  have hYball : chargePower d (-1) Q * Complex.log Q ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
    rw [mem_ball_zero_iff]
    linarith [hYρ]
  -- the Taylor remainder of each order
  have hTay : ∀ j, j < K → ‖gn π j q (chargeArguments d q Q) w -
      ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
        chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
          (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)‖ ≤
        2 * ((K : ℝ) + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) *
          ((‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) / ρ) ^ K := by
    intro j _
    obtain ⟨_, _, c3⟩ := chargeTaylor_apply d hd hθ₀ hr hroom (show (1 : ℝ) ≤ B + 1 by linarith)
      (gn π j) (hgA j) (fun q' hq' ζ' hζ' w' hw' => hgb j q' ζ' w' hq' hζ' hw')
    have hc3 := c3 K (q, w) ⟨hq, by linarith, hw⟩ _ hXball _ hYball
    have hsumeq : (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
        chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
          (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) =
        ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
          chargeTaylorCoeff (fun x s t => gn π j x.1 (chargeZeta d x.1 s t) x.2) i k (q, w) *
            chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      have hfun : chargeTaylorFun d gn π j = fun x s t => gn π j x.1 (chargeZeta d x.1 s t) x.2 :=
        rfl
      rw [hfun]
      ring
    rw [chargeArguments_eq_zeta, hsumeq]
    exact hc3
  -- the fringe-to-profile gap of each order
  set ζ := chargeArguments d q Q with hζdef
  set E : ℝ := A * (max ‖ζ 0‖ ‖ζ 1‖ ^ K + R⁻¹ ^ K) with hEdef
  have h1 : ∀ j, j < J → ‖frπ j R q ζ w - gn π j q ζ w‖ ≤ E * G ^ (j + 1) * (j.factorial : ℝ) := by
    intro j _
    have := hlim j R q ζ w hq hqR hζb hw hrat
    calc _ ≤ _ := this
      _ = _ := by rw [hEdef]; ring
  have h2 : ∀ j, j < J → ‖gn π j q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) :=
    fun j _ => hgb j q _ w hq hζ hw
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    have : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
    positivity
  have hθ0 : 0 ≤ (‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) / ρ :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hρpos.le
  have hA_norm := chargeLemmaA_norm
    (fun j => frπ j R q ζ w)
    (fun j => gn π j q ζ w)
    (fun j => ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
      chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
        (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k))
    Q hx1 (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) K J hKJ
    G E
    ((‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) / ρ)
    hG hE0 hθ0 hGJ h1 h2 (fun j hj => hTay j hj)
  have hLnn : 0 ≤ 1 + Real.log ‖Q‖ := by
    have := Real.log_nonneg hx1
    linarith
  set W := ‖Q‖ ^ ((π.2.1 : ℝ) / d) * (1 + Real.log ‖Q‖) ^ π.2.2.2 with hWdef
  have hpreW : ‖chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2‖ ≤
      Cp * W := by
    have e : chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 =
        chargePrefactor d π q Q := by
      unfold chargePrefactor chargeQFactor
      ring
    rw [e, hWdef]
    exact hCp q Q hq1 hqB hQ hx1
  have hWnn : 0 ≤ W :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg hLnn _)
  have hθbound := chargeTheta_bound d Q hx1 ρ hρpos
  -- the profile error term
  obtain ⟨θ', hθ'0, hθ'b, hθ'E⟩ := chargeProfileError_le d hd (show (1 : ℝ) ≤ B + 1 by linarith)
    q Q R hq1 (by linarith) hx1 hR1 K
  have hEθ : 2 * (E * G) ≤ 4 * A * G * θ' ^ K := by
    have hE' : E ≤ A * (2 * θ' ^ K) := by
      rw [hEdef]
      exact mul_le_mul_of_nonneg_left hθ'E hA
    have := mul_le_mul_of_nonneg_right hE' hG.le
    linarith
  have hCW : 0 ≤ Cp * W := mul_nonneg hCp0 hWnn
  have key1 : Cp * W * (2 * (E * G)) ≤ CI * ‖Q‖ ^ (-(N : ℝ) / d) := by
    calc Cp * W * (2 * (E * G)) ≤ Cp * W * (4 * A * G * θ' ^ K) :=
          mul_le_mul_of_nonneg_left hEθ hCW
      _ = Cp * (‖Q‖ ^ ((π.2.1 : ℝ) / d) * (1 + Real.log ‖Q‖) ^ π.2.2.2) *
            ((4 * A * G) * θ' ^ K) := by rw [hWdef]
      _ ≤ CI * ‖Q‖ ^ (-(N : ℝ) / d) := hI ‖Q‖ hx1 θ' hθ'0 hθ'b
  have key2 : Cp * W * (2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹)) ≤
      CII * ‖Q‖ ^ (-(N : ℝ) / d) := by
    calc Cp * W * (2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹)) =
          Cp * (‖Q‖ ^ ((π.2.1 : ℝ) / d) * (1 + Real.log ‖Q‖) ^ π.2.2.2) *
            (2 * G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) := by
          rw [hWdef]
          ring
      _ ≤ CII * ‖Q‖ ^ (-(N : ℝ) / d) := hII ‖Q‖ hx1
  set θ := (‖chargePower d (-1) Q‖ + ‖chargePower d (-1) Q * Complex.log Q‖) / ρ with hθdef
  have key3 : Cp * W * (S * θ ^ K) ≤ CIII * ‖Q‖ ^ (-(N : ℝ) / d) := by
    calc Cp * W * (S * θ ^ K) = Cp * (‖Q‖ ^ ((π.2.1 : ℝ) / d) * (1 + Real.log ‖Q‖) ^ π.2.2.2) *
          (S * θ ^ K) := by
          rw [hWdef]
      _ ≤ CIII * ‖Q‖ ^ (-(N : ℝ) / d) := hIII ‖Q‖ hx1 _ hθ0 hθbound
  have hK0 : 0 ≤ ‖Q‖ ^ K := pow_nonneg hQ0.le _
  have hT1 : 0 ≤ 2 * (E * G) := mul_nonneg (by norm_num) (mul_nonneg hE0 hG.le)
  have hT2 : 0 ≤ 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (pow_nonneg hG.le _) (Nat.cast_nonneg _)) (inv_nonneg.mpr hK0))
  have hT3 : 0 ≤ S * θ ^ K := mul_nonneg hS0 (pow_nonneg hθ0 _)
  calc ‖(chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
          (∑ j ∈ Finset.range J, frπ j R q ζ w * Q⁻¹ ^ j) -
        (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
          (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
              chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
              Q⁻¹ ^ j)‖
      ≤ ‖chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2‖ *
          (2 * (E * G) + 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) + S * θ ^ K) := by
        have hA' := hA_norm
        rw [← hSdef] at hA'
        exact hA'
    _ ≤ (Cp * W) * (2 * (E * G) + 2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹) +
          S * θ ^ K) :=
        mul_le_mul_of_nonneg_right hpreW (add_nonneg (add_nonneg hT1 hT2) hT3)
    _ = Cp * W * (2 * (E * G)) + Cp * W * (2 * (G ^ (K + 1) * (K.factorial : ℝ) * (‖Q‖ ^ K)⁻¹)) +
          Cp * W * (S * θ ^ K) := by ring
    _ ≤ CI * ‖Q‖ ^ (-(N : ℝ) / d) + CII * ‖Q‖ ^ (-(N : ℝ) / d) + CIII * ‖Q‖ ^ (-(N : ℝ) / d) := by
        linarith [key1, key2, key3]
    _ = (CI + CII + CIII) * ‖Q‖ ^ (-(N : ℝ) / d) := by ring

/-- The second field of the bounded transition for one charge: the fringe term against the
bounded formal term of order `N`, with the moment coefficients of the profile polynomials. -/
private theorem chargeBounded_level {θ₀ s₀ α₀ r cap : ℝ} {d : ℕ} (hd : 0 < d) (hθ₀ : 1 ≤ θ₀)
    (hr : 16 * (d : ℝ) + 32 ≤ r) (hcap : 8 < cap) {upper : Bool} {room : Set (ComplexSpace a)}
    (hroom : IsOpen room) (P : Finset (ℤ × ℤ × ℕ × ℕ))
    (fr : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (hinf : ∀ π j α, AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => inf π j α p.1 p.2.1 p.2.2)
        (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room))
    (G1 G2 : ℤ × ℤ × ℕ × ℕ → ℝ) (C : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ)
    (hG1 : ∀ π, 0 < G1 π) (hG2 : ∀ π, 0 < G2 π) (hC : ∀ π M, 0 < C π M)
    (hgev : ∀ π (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
            ‖fr π j R q ζ w‖ ≤ G1 π ^ (j + 1) * (j.factorial : ℝ))
    (hanc : ∀ π (M j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fr π j R q ζ w - chargeProf M inf π j q ζ w‖ ≤
          C π M * G2 π ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ M + R⁻¹ ^ M))
    (B : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T_bd constant : ℝ, 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ‖q‖ ≤ B → T_bd < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖chargeFringeTerm d P fr J R q Q w -
                chargeBoundedTerm d N (chargeBoundedPrefs d P)
                  (fun π' κ q' w' => chargeBoundedFormalAux d P (chargeProfMoment d inf) π' κ (q', w'))
                  q Q w‖ ≤
              constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
  set Mmax := P.sup (chargeShift d) with hMdef
  set K := 2 * (N + Mmax) + N + 1 + ∑ π ∈ P, π.2.1.natAbs with hKdef
  have hr0 : 0 < r := by
    have : (0 : ℝ) ≤ 16 * (d : ℝ) := by positivity
    linarith
  set gn := chargeProf K inf with hgndef
  set Gp : ℤ × ℤ × ℕ × ℕ → ℝ := fun π => (1 + C π K * (r ^ K + 1)) * (G1 π + G2 π) with hGpdef
  have hA1 : ∀ π, 1 ≤ 1 + C π K * (r ^ K + 1) := fun π => by
    have := hC π K
    have : 0 ≤ C π K * (r ^ K + 1) := by positivity
    linarith
  have hGp_pos : ∀ π, 0 < Gp π := fun π => by
    have := hG1 π
    have := hG2 π
    have := hA1 π
    simp only [hGpdef]
    positivity
  have hG2Gp : ∀ π, G2 π ≤ Gp π := fun π => by
    have := hG1 π
    have := hG2 π
    have := hA1 π
    simp only [hGpdef]
    nlinarith
  set Gs : ℝ := 1 + ∑ π ∈ P, Gp π with hGsdef
  have hGs_pos : 0 < Gs := by
    have : 0 ≤ ∑ π ∈ P, Gp π := Finset.sum_nonneg (fun π _ => (hGp_pos π).le)
    linarith
  have hGp_le : ∀ π ∈ P, Gp π ≤ Gs := fun π hπ => by
    have := Finset.single_le_sum (fun π _ => (hGp_pos π).le) hπ
    linarith
  have hMle : ∀ π ∈ P, chargeShift d π ≤ Mmax := fun π hπ => Finset.le_sup (f := chargeShift d) hπ
  have hKN : 2 * (N + Mmax) ≤ K := by
    rw [hKdef]
    omega
  have hKβ : ∀ π ∈ P, (π.2.1 : ℝ) + N + 1 ≤ K := by
    intro π hπ
    have h1 : π.2.1.natAbs ≤ ∑ π' ∈ P, π'.2.1.natAbs :=
      Finset.single_le_sum (f := fun π' : ℤ × ℤ × ℕ × ℕ => π'.2.1.natAbs)
        (fun _ _ => Nat.zero_le _) hπ
    have h2 : N + π.2.1.natAbs + 1 ≤ K := by
      rw [hKdef]
      omega
    have h3 : π.2.1 ≤ ((π.2.1.natAbs : ℕ) : ℤ) := by omega
    have h4 : ((π.2.1 : ℤ) : ℝ) ≤ ((π.2.1.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact le_abs_self _
    have h5 : ((N + π.2.1.natAbs + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2
    push_cast at h5
    linarith
  set Bc : ℝ := max B 1 with hBcdef
  have hBc : 1 ≤ Bc := le_max_right _ _
  have hgb_pi : ∀ π : ℤ × ℤ × ℕ × ℕ, ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ chargeZ r → w ∈ room →
        ‖gn π j q ζ w‖ ≤ Gp π ^ (j + 1) * (j.factorial : ℝ) :=
    fun π => chargeProf_bound hθ₀ hcap (fr π) (gn π) (G1 π) (G2 π) (C π K) (hG1 π) (hG2 π)
      (hC π K) K (hgev π) (hanc π K)
  have hlim_pi : ∀ π : ℤ × ℤ × ℕ × ℕ, ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ)
      (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R →
        ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r → w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
          ‖fr π j R q ζ w - gn π j q ζ w‖ ≤
            C π K * Gp π ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ K + R⁻¹ ^ K) := by
    intro π j R q ζ w h1 h2 h3 h4 h5
    have hb := hanc π K j R q ζ w h1 h2 h3 h4 h5
    have hR : 0 < R := by linarith [norm_nonneg q]
    have hpow : G2 π ^ (j + 1) ≤ Gp π ^ (j + 1) := pow_le_pow_left₀ (hG2 π).le (hG2Gp π) _
    have hX : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ K + R⁻¹ ^ K := by
      have : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
      positivity
    have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    have hCK := hC π K
    calc _ ≤ _ := hb
      _ ≤ C π K * Gp π ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ K + R⁻¹ ^ K) := by
        gcongr
  have hEπ : ∀ π : ℤ × ℤ × ℕ × ℕ, ∃ Ce T : ℝ, 0 ≤ Ce ∧ (π ∈ P → ∀ (q Q : ℂ) (w : ComplexSpace a)
      (R : ℝ) (J : ℕ), q ∈ additiveInnerRoom θ₀ α₀ upper → 1 ≤ ‖q‖ → ‖q‖ ≤ Bc → w ∈ room →
        Q ≠ 0 → T < ‖Q‖ → ‖Q‖ ≤ 8 * R → R ≤ 8 * ‖Q‖ → Gp π * (J : ℝ) ≤ ‖Q‖ / 2 → K ≤ J →
        ‖(chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range J, fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
          (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
                chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                  (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
                Q⁻¹ ^ j)‖ ≤ Ce * ‖Q‖ ^ (-(N : ℝ) / d)) := by
    intro π
    by_cases hπ : π ∈ P
    · obtain ⟨Ce, T, hCe, hCT⟩ := chargeEstimate_pi d hd N π K (hKβ π hπ) gn (fr π)
        hθ₀ hr hcap hroom hBc (Gp π) (C π K) (hGp_pos π) (hC π K).le
        (fun j => chargeProf_analytic inf hinf K π j) (hgb_pi π) (hlim_pi π)
      exact ⟨Ce, T, hCe, fun _ => hCT⟩
    · exact ⟨0, 0, le_refl _, fun h => absurd h hπ⟩
  have hBπ : ∀ π : ℤ × ℤ × ℕ × ℕ, ∃ Cb : ℝ, 0 ≤ Cb ∧ (π ∈ P → ∀ (q Q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → 1 ≤ ‖q‖ → ‖q‖ ≤ Bc → w ∈ room → Q ≠ 0 → 1 ≤ ‖Q‖ →
        ‖(chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
                chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                  (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
                Q⁻¹ ^ j) -
          ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
            (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
              chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
                (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
                  (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
            else 0)‖ ≤ Cb * ‖Q‖ ^ (-(N : ℝ) / d)) := by
    intro π
    by_cases hπ : π ∈ P
    · obtain ⟨Cb, hCb0, hCb⟩ := chargeLemmaB_pi d hd N Mmax K hN hKN π (hMle π hπ) gn
        hθ₀ hr hroom hBc (Gp π) (hGp_pos π) (fun j => chargeProf_analytic inf hinf K π j)
        (hgb_pi π)
      exact ⟨Cb, hCb0, fun _ => hCb⟩
    · exact ⟨0, le_refl _, fun h => absurd h hπ⟩
  choose CE TE hCE hCEst using hEπ
  choose CB hCB0 hCBst using hBπ
  have hCsum : 0 ≤ ∑ π ∈ P, (CE π + CB π) :=
    Finset.sum_nonneg (fun π _ => add_nonneg (hCE π) (hCB0 π))
  have hTsum : 0 ≤ ∑ π ∈ P, |TE π| := Finset.sum_nonneg (fun π _ => abs_nonneg _)
  refine ⟨1 / (2 * Gs), by positivity, fun proportion hp hpl => ?_⟩
  have hGsp : Gs * proportion ≤ 1 / 2 := by
    calc Gs * proportion ≤ Gs * (1 / (2 * Gs)) := mul_le_mul_of_nonneg_left hpl hGs_pos.le
      _ = 1 / 2 := by field_simp
  have hK2 : 0 ≤ 2 * (K : ℝ) / proportion := by positivity
  refine ⟨(∑ π ∈ P, |TE π|) + 4 * Bc + 8 + 2 * (K : ℝ) / proportion + 1,
    (∑ π ∈ P, (CE π + CB π)) + 1, by positivity, fun q Q hwide hqB hT w hw R hR1 hR2 J hJ1 hJ2 => ?_⟩
  have hQpos : 0 < ‖Q‖ := by linarith
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQpos
  have hQ1 : 1 ≤ ‖Q‖ := by linarith
  have hwide' := hwide
  simp only [additiveWideClockRoom, Set.mem_setOf_eq] at hwide'
  obtain ⟨h1, -, -, h4, -⟩ := hwide'
  have hqin : q ∈ additiveInnerRoom θ₀ α₀ upper := by
    simp only [additiveInnerRoom, Set.mem_setOf_eq]
    exact ⟨h1, h4⟩
  have hq1 : 1 ≤ ‖q‖ := by
    have := Complex.re_le_norm q
    linarith
  have hqB' : ‖q‖ ≤ Bc := le_trans hqB (le_max_left _ _)
  have hKJ : K ≤ J := by
    have h2K : 2 * (K : ℝ) / proportion < ‖Q‖ := by linarith
    have h2K' : 2 * (K : ℝ) < proportion * ‖Q‖ := by
      have := (div_lt_iff₀ hp).mp h2K
      linarith [mul_comm ‖Q‖ proportion]
    have hKJr : (K : ℝ) ≤ J := by linarith
    exact_mod_cast hKJr
  have hR8 : ‖Q‖ ≤ 8 * R := by linarith
  have hR8' : R ≤ 8 * ‖Q‖ := by linarith
  have hTπ : ∀ π ∈ P, TE π < ‖Q‖ := fun π hπ => by
    have h1 := Finset.single_le_sum (f := fun π => |TE π|) (fun π _ => abs_nonneg _) hπ
    have h2 := le_abs_self (TE π)
    linarith
  have hGJπ : ∀ π ∈ P, Gp π * (J : ℝ) ≤ ‖Q‖ / 2 := fun π hπ => by
    have h1 : Gp π ≤ Gs := hGp_le π hπ
    have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    calc Gp π * (J : ℝ) ≤ Gs * (J : ℝ) := mul_le_mul_of_nonneg_right h1 hJ0
      _ ≤ Gs * (proportion * ‖Q‖) := mul_le_mul_of_nonneg_left hJ2 hGs_pos.le
      _ = (Gs * proportion) * ‖Q‖ := by ring
      _ ≤ (1 / 2) * ‖Q‖ := mul_le_mul_of_nonneg_right hGsp hQpos.le
      _ = ‖Q‖ / 2 := by ring
  have hpre_eq : ∀ π : ℤ × ℤ × ℕ × ℕ, ∀ j : ℕ, chargePrefactor d π q Q *
      fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j =
      (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
        (fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) := by
    intro π j
    unfold chargePrefactor chargeQFactor
    ring
  have hper : ∀ π ∈ P, ‖(chargePrefactor d π q Q) *
        (∑ j ∈ Finset.range J, fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
      ∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0)‖ ≤ (CE π + CB π) * ‖Q‖ ^ (-(N : ℝ) / d) := by
    intro π hπ
    have hpreq : chargePrefactor d π q Q * (∑ j ∈ Finset.range J,
          fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) =
        (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
          (∑ j ∈ Finset.range J, fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) := by
      unfold chargePrefactor chargeQFactor
      ring
    rw [hpreq]
    have hA := hCEst π hπ q Q w R J hqin hq1 hqB' hw hQne (hTπ π hπ) hR8 hR8' (hGJπ π hπ) hKJ
    have hB := hCBst π hπ q Q w hqin hq1 hqB' hw hQne hQ1
    rw [show chargeBd d N P = N + Mmax from rfl]
    calc _ = ‖((chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range J, fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
          (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
                chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                  (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
                Q⁻¹ ^ j)) +
        ((chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
                chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                  (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
                Q⁻¹ ^ j) -
          ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
            (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
              chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
                (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
                  (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
            else 0))‖ := by
          congr 1
          ring
      _ ≤ ‖((chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range J, fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
          (chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
                chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                  (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
                Q⁻¹ ^ j))‖ +
        ‖(chargeQFactor d π q * chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2) *
            (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range (K - i),
                chargeTaylorCoeff (chargeTaylorFun d gn π j) i k (q, w) *
                  (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ k)) *
                Q⁻¹ ^ j) -
          ∑ I ∈ Finset.range (N + Mmax), ∑ k ∈ Finset.range (N + Mmax),
            (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
              chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
                (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
                  (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
            else 0)‖ := norm_add_le _ _
      _ ≤ CE π * ‖Q‖ ^ (-(N : ℝ) / d) + CB π * ‖Q‖ ^ (-(N : ℝ) / d) := add_le_add hA hB
      _ = (CE π + CB π) * ‖Q‖ ^ (-(N : ℝ) / d) := by ring
  have hpow_le : ‖Q‖ ^ (-(N : ℝ) / d) ≤ (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
    have hX : (‖Q‖ ^ (-(1 : ℝ) / d)) ^ N = ‖Q‖ ^ (-(N : ℝ) / d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      congr 1
      ring
    rw [← hX, mul_pow]
    apply le_mul_of_one_le_right (pow_nonneg (Real.rpow_nonneg hQpos.le _) _)
    exact one_le_pow₀ (by have := Real.log_nonneg hQ1; linarith)
  have hconv : ∀ π I k, I < chargeBd d N P → k < chargeBd d N P →
      chargeProfMoment d inf π I k (q, w) = chargeMomentCoeff d gn π I k (q, w) := by
    intro π I k hI hk
    have hIK : I + k + 1 ≤ K := by
      unfold chargeBd at hI hk
      omega
    unfold chargeProfMoment chargeMomentCoeff
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · exact (chargeProf_coeff_stable d hd hθ₀ hr hcap hroom (fr π) inf hinf π (G2 π) (hG2 π)
        (C π) (hC π) (hanc π) j (I + k + 1) K hIK (I - d * j) k (by omega) (q, w) hqin hw).symm
    · rfl
  have hsum_eq : ∀ π ∈ P, (∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
      if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
        chargeQFactor d π q * chargeProfMoment d inf π I k (q, w) *
          (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
            (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
      else 0) =
      ∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
        if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0 := by
    intro π _
    refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun k hk => ?_
    rw [hconv π I k (Finset.mem_range.mp hI) (Finset.mem_range.mp hk)]
  rw [chargeBoundedTerm_eq_fringe d hd hQne N P (chargeProfMoment d inf) q w,
    Finset.sum_congr rfl hsum_eq]
  unfold chargeFringeTerm
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ π ∈ P, (chargePrefactor d π q Q * (∑ j ∈ Finset.range J,
        fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
      ∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0))‖
      ≤ ∑ π ∈ P, ‖chargePrefactor d π q Q * (∑ j ∈ Finset.range J,
        fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) -
      ∑ I ∈ Finset.range (chargeBd d N P), ∑ k ∈ Finset.range (chargeBd d N P),
        (if (chargeRegroup d π I k).2 0 + (chargeRegroup d π I k).2 1 < N then
          chargeQFactor d π q * chargeMomentCoeff d gn π I k (q, w) *
            (chargePower d π.2.1 Q * Complex.log Q ^ π.2.2.2 *
              (chargePower d (-1) Q ^ I * (chargePower d (-1) Q * Complex.log Q) ^ k))
        else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ π ∈ P, (CE π + CB π) * ‖Q‖ ^ (-(N : ℝ) / d) :=
        Finset.sum_le_sum (fun π hπ => hper π hπ)
    _ = (∑ π ∈ P, (CE π + CB π)) * ‖Q‖ ^ (-(N : ℝ) / d) := by rw [Finset.sum_mul]
    _ ≤ ((∑ π ∈ P, (CE π + CB π)) + 1) * ‖Q‖ ^ (-(N : ℝ) / d) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hQpos.le _)
    _ ≤ ((∑ π ∈ P, (CE π + CB π)) + 1) * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)

end ChargeBoundedMachinery

/-- The bounded inner clock transition of a charge description from its infinite-anchor profile jets:
for fringe coefficients read under the ratio cap `cap > 8`, infinite-anchor jets analytic on the
inner room and close to the formal series, and the profile approximation `infinite_anchor` under the
same cap, there are finitely many bounded prefactors `Q^{β/d} (log Q)^f` per charge and coefficients
analytic in `(q, w)` such that for bounded `q` and large `Q` the fringe term at the optimal order is
approximated by the bounded formal term of every positive order `N` up to
`(‖Q‖^{-1/d} (1 + log ‖Q‖)) ^ N`: the fields `boundedFormal` and `bounded_transition` of a charge
description (spread `2`). Source: `06-additive.tex:1279–1312,1321–1335,1385–1434`. -/
theorem exists_chargeBounded_transition_of_infinite {θ₀ s₀ α₀ r cap : ℝ} {d : ℕ} (hd : 0 < d)
    (hθ₀ : 1 ≤ θ₀) (hr : 16 * (d : ℝ) + 32 ≤ r) (hcap : 8 < cap) {upper : Bool} {room : Set (ComplexSpace a)}
    (hroom : IsOpen room) (prefactors : ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
    (fringe : ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (formal : ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ)
    (infinite : ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (hgevrey : ∀ n π, ∃ G : ℝ, 0 < G ∧
      ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
            ‖fringe n π j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (hformal_an : ∀ n π jQ jq κ, AnalyticOnNhd ℂ (formal n π jQ jq κ) room)
    (hformal_bd : ∀ n π, ∃ G : ℝ, 0 < G ∧
      ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
        ‖formal n π jQ jq κ w‖ ≤
          G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i))
    (hinf_an : ∀ n π jQ α,
      AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite n π jQ α p.1 p.2.1 p.2.2)
        (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room))
    (hinf_anchor : ∀ n π, ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
      0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r / 2) →
        w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
          ‖fringe n π jQ R q ζ w - chargeProfileSum N (infinite n π jQ) q ζ w‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N))
    (hinf_formal : ∀ n π (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
      0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ' ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖infinite n π jQ α q ζ' w -
              ∑ jq ∈ Finset.range J,
                chargeSeries (fun κ' => formal n π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                  ζ' * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))) :
    ∃ (boundedPrefactors : ℕ → Finset (ℤ × ℕ))
      (boundedFormal : ℕ → ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ),
      (∀ n π κ,
        AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => boundedFormal n π κ p.1 p.2)
          (additiveInnerRoom θ₀ α₀ upper ×ˢ room)) ∧
      (∀ n (B : ℝ) (N : ℕ), 0 < N → ∃ proportion₀ : ℝ,
        0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ T_bd constant : ℝ, 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ‖q‖ ≤ B → T_bd < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖chargeFringeTerm d (prefactors n) (fringe n) J R q Q w -
                chargeBoundedTerm d N (boundedPrefactors n) (boundedFormal n) q Q w‖ ≤
              constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) := by
  have h2r : 2 * r / 2 = r := by ring
  choose G1 hG1 hgev using hgevrey
  choose G2 hG2 hanc0 using hinf_anchor
  choose C hC hanc1 using hanc0
  have hanc : ∀ n π (M j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) r →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fringe n π j R q ζ w - chargeProf M (infinite n) π j q ζ w‖ ≤
          C n π M * G2 n π ^ (j + 1) * (j.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ M + R⁻¹ ^ M) := by
    intro n π M j R q ζ w hq hqR hζ hw hrat
    exact hanc1 n π M j R q ζ w hq hqR (by rw [h2r]; exact hζ) hw hrat
  refine ⟨fun n => chargeBoundedPrefs d (prefactors n),
    fun n π' κ q w => chargeBoundedFormalAux d (prefactors n) (chargeProfMoment d (infinite n))
      π' κ (q, w), ?_, ?_⟩
  · intro n π κ
    refine chargeBoundedFormalAux_analyticOn d hθ₀ (prefactors n)
      (chargeProfMoment d (infinite n)) (fun π I k => ?_) π κ
    exact chargeMomentCoeff_analyticOn d hd hθ₀ hr hroom (chargeProf (I + k + 1) (infinite n))
      (fun π j => chargeProf_analytic (infinite n) (hinf_an n) (I + k + 1) π j)
      (fun π j => ⟨_, fun q hq ζ hζ w hw => chargeProf_bound hθ₀ hcap (fringe n π)
        (chargeProf (I + k + 1) (infinite n) π) (G1 n π) (G2 n π) (C n π (I + k + 1))
        (hG1 n π) (hG2 n π) (hC n π (I + k + 1)) (I + k + 1) (hgev n π) (hanc n π (I + k + 1))
        j q ζ w hq hζ hw⟩) π I k
  · intro n B N hN
    exact chargeBounded_level hd hθ₀ hr hcap hroom (prefactors n) (fringe n) (infinite n)
      (hinf_an n) (G1 n) (G2 n) (C n) (hG1 n) (hG2 n) (hC n) (hgev n) (hanc n) B N hN

end Hilbert16.AdditiveA
