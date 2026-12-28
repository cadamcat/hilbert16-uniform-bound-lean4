import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantReal
import Hilbert16.PackageProofs.PathEstimates.Construction.TaylorPoly
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The exponential interpolant commutes with complex conjugation of its variable. -/
private theorem expInterpolant_star {n : ℕ} (b x : Space n) (δ a : ℝ) (z : ℂ) :
    expInterpolant b x δ a (star z) = fun j => star (expInterpolant b x δ a z j) := by
  funext j
  simp only [expInterpolant, Complex.star_def, map_add, map_mul, map_sub, map_neg, map_pow,
    Complex.conj_ofReal, ← Complex.exp_conj]

/-- Squares of a function tending to `+∞` tend to `+∞`. -/
private theorem tendsto_sq_atTop_of_tendsto_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun u : ℝ => f u ^ 2) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  rcases lt_or_ge 0 M with hM | hM
  · filter_upwards [hf.eventually (eventually_ge_atTop (Real.sqrt M + 1))] with u hu
    nlinarith [Real.sq_sqrt hM.le, Real.sqrt_nonneg M]
  · filter_upwards with u using hM.trans (sq_nonneg (f u))

/-- The Gaussian exponent tends to `-∞` along the forward ray. -/
private theorem tendsto_exp_neg_sq_atBot {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    Tendsto (fun u : ℝ => -(δ * (u - a)) ^ 2) atTop atBot := by
  have hlin : Tendsto (fun u : ℝ => δ * (u - a)) atTop atTop :=
    Tendsto.const_mul_atTop hδ
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id)
  have hsq := tendsto_sq_atTop_of_tendsto_atTop hlin
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [hsq.eventually (eventually_ge_atTop (-M))] with u hu
  linarith

/-- Every coordinate of the exponential interpolant returns to the germ. -/
private theorem tendsto_coordinate_expInterpolant {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ)
    (a : ℝ) (j : Fin n) :
    Tendsto (fun u : ℝ => (b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) : ℝ))
      atTop (𝓝 (b j)) := by
  have hexp : Tendsto (fun u : ℝ => Real.exp (-(δ * (u - a)) ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_exp_neg_sq_atBot hδ a)
  have h := (hexp.const_mul (x j - b j)).const_add (b j)
  simpa using h

/-- The exponential interpolant returns to the germ. -/
private theorem tendsto_expInterpolant {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    Tendsto (fun u : ℝ => expInterpolant b x δ a u) atTop (𝓝 (fun j => (b j : ℂ))) := by
  rw [tendsto_pi_nhds]
  intro j
  have hc : Tendsto (fun u : ℝ => ((b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 ((b j : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto ((b j : ℝ))).comp
      (tendsto_coordinate_expInterpolant b x hδ a j)
  refine hc.congr fun u => ?_
  exact (congrFun (expInterpolant_real b x δ a u) j).symm

/- Proof sketch. `start := S`, `halfWidth := 1`, `domain := {z | S < z.re ∧ |z.im| < 1}` (open:
`isOpen_lt` twice); `holomorphic` from `expInterpolant_analyticAt` (Pending/ExpInterpolantAnalytic.lean);
`real_symmetric` by `funext; simp [expInterpolant, ← Complex.exp_conj, map_mul, map_pow]`;
`real_reference u j := b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2)`, `real_agreement` from
`expInterpolant_real` (Pending/ExpInterpolantReal.lean); `return_to_germ`: `tendsto_pi_nhds`, each coordinate
tends to `b j` since `-(δ (u - a))² → -∞` (`Real.tendsto_exp_atBot.comp`, `tendsto_pow_atTop`,
`Complex.continuous_ofReal`); `slow_jets`: for `r ≥ 1`, `realJet r` of
`v ↦ ((b j + c e^{-(δ (v - a))²} : ℝ) : ℂ)` is `v ↦ ((c δ^r p_r (δ (v - a)) e^{-(δ (v - a))²} : ℝ) : ℂ)` with
the polynomials `p_0 = 1`, `p_{r+1} s = p_r' s - 2 s p_r s` (induction on `r`, `deriv` of
`Complex.ofReal ∘ ·`), and `p_r (s) e^{-s²} → 0` as `s → ∞` (`tendsto_pow_mul_exp_neg_atTop_nhds_zero`
after `e^{-s²} ≤ e^{-s}` for `s ≥ 1`, or `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` with `s²`). -/
private theorem hasDerivAt_mul {f g : ℝ → ℝ} {f' g' u : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun x => f x * g x) (f' * g u + f u * g') u := by
  have hf' : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') u :=
    hasDerivAt_iff_hasFDerivAt.mp hf
  have hg' : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') u :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  have h := ContinuousLinearMap.hasFDerivAt_of_bilinear (x := u)
    (B := ContinuousLinearMap.mul ℝ ℝ) hf' hg'
  have hh := h.hasDerivAt
  convert hh using 1
  · ext y
    simp
  · simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]
    ring

private theorem hasDerivAt_add {f g : ℝ → ℝ} {f' g' u : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun x => f x + g x) (f' + g') u := by
  have hf' : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') u :=
    hasDerivAt_iff_hasFDerivAt.mp hf
  have hg' : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') u :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  have h : HasFDerivAt (fun x => f x + g x)
      (ContinuousLinearMap.toSpanSingleton ℝ f' + ContinuousLinearMap.toSpanSingleton ℝ g') u :=
    hf'.add hg'
  have hh := h.hasDerivAt
  convert hh using 1
  simp [ContinuousLinearMap.toSpanSingleton_apply]

private theorem hasDerivAt_neg {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x => -f x) (-f') u := by
  have hf' : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') u :=
    hasDerivAt_iff_hasFDerivAt.mp hf
  have h := hf'.neg
  have hh := h.hasDerivAt
  convert hh using 1
  simp [ContinuousLinearMap.toSpanSingleton_apply]

private theorem hasDerivAt_const_mul (c : ℝ) {g : ℝ → ℝ} {g' u : ℝ} (hg : HasDerivAt g g' u) :
    HasDerivAt (fun x => c * g x) (c * g') u := by
  have h := hasDerivAt_mul (hasDerivAt_const u c) hg
  simpa using h

private theorem hasDerivAt_comp {f g : ℝ → ℝ} {f' g' u : ℝ}
    (hf : HasDerivAt f f' (g u)) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun x => f (g x)) (f' * g') u := by
  have hf' : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') (g u) :=
    hasDerivAt_iff_hasFDerivAt.mp hf
  have hg' : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') u :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  have h := hf'.comp u hg'
  have hh := h.hasDerivAt
  convert hh using 1
  · rfl
  · simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]

private theorem hasDerivAt_exp_real (u : ℝ) : HasDerivAt Real.exp (Real.exp u) u := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun h : ℝ => Real.exp (u + h) - Real.exp u - h * Real.exp u) =O[𝓝 (0:ℝ)]
      (fun h : ℝ => h ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (2 * Real.exp u) ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with h hh
    have hh1 : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hh
    have hsmall : ‖h‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hh1.le
    have hkey : Real.exp (u + h) - Real.exp u - h * Real.exp u
        = Real.exp u * (Real.exp h - 1 - h) := by
      rw [Real.exp_add]; ring
    have hb : ‖Real.exp h - 1 - h‖ ≤ ‖h‖ ^ 2 := Real.norm_exp_sub_one_sub_id_le hsmall
    rw [hkey, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
    calc Real.exp u * |Real.exp h - 1 - h|
        ≤ Real.exp u * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hb) (Real.exp_pos u).le
      _ ≤ 2 * Real.exp u * ‖h ^ 2‖ := by
          rw [norm_pow]
          nlinarith [Real.exp_pos u, sq_nonneg ‖h‖]
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num : (1:ℕ) < 2))

/-- The derivative of the Gaussian profile. -/
private theorem hasDerivAt_gauss (δ a : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (-(δ * (v - a)) ^ 2))
      (Real.exp (-(δ * (u - a)) ^ 2) * (-(2 * δ ^ 2 * (u - a)))) u := by
  have hid : HasDerivAt (fun v : ℝ => v - a) 1 u := by
    have h := hasDerivAt_add (hasDerivAt_id u) (hasDerivAt_const u (-a))
    simpa [sub_eq_add_neg] using h
  have hlin : HasDerivAt (fun v : ℝ => δ * (v - a)) δ u := by
    have h := hasDerivAt_const_mul δ hid
    simpa using h
  have hsq : HasDerivAt (fun v : ℝ => (δ * (v - a)) ^ 2)
      (δ * (δ * (u - a)) + (δ * (u - a)) * δ) u := by
    have h := hasDerivAt_mul hlin hlin
    rw [show (fun x : ℝ => δ * (x - a) * (δ * (x - a))) = (fun v : ℝ => (δ * (v - a)) ^ 2)
      from by funext x; ring] at h
    exact h
  have hneg : HasDerivAt (fun v : ℝ => -(δ * (v - a)) ^ 2)
      (-(δ * (δ * (u - a)) + (δ * (u - a)) * δ)) u :=
    hasDerivAt_neg hsq
  have hcomp : HasDerivAt (fun v : ℝ => Real.exp (-(δ * (v - a)) ^ 2))
      (Real.exp (-(δ * (u - a)) ^ 2) * (-(δ * (δ * (u - a)) + δ * (u - a) * δ))) u :=
    hasDerivAt_comp (hasDerivAt_exp_real (-(δ * (u - a)) ^ 2)) hneg
  convert hcomp using 1
  ring


private theorem polynomial_derivative_exists (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, ∀ u : ℝ,
      HasDerivAt (fun v : ℝ => p.eval v) (q.eval u) u := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨0, fun u => ?_⟩
    simpa using hasDerivAt_const u c
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', fun u => ?_⟩
    simpa only [Polynomial.eval_add] using hasDerivAt_add (hp' u) (hq' u)
  | monomial k c ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * Polynomial.X + Polynomial.C c * Polynomial.X ^ k, fun u => ?_⟩
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, pow_succ, mul_assoc, mul_one, id_eq]
      using hasDerivAt_mul (hq u) (hasDerivAt_id u)

private theorem hasDerivAt_ofReal {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun v : ℝ => (f v : ℂ)) (f' : ℂ) u := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp u
    (hasDerivAt_iff_hasFDerivAt.mp hf)).hasDerivAt
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_def, Complex.ofRealCLM_apply]
    using h

private theorem realJet_succ_eq (k : ℕ) (f : ℝ → ℂ) :
    realJet (k + 1) f = deriv (realJet k f) := by
  rw [realJet, realJet, Function.iterate_succ_apply']

private theorem realJet_reference {n : ℕ} (b x : Space n) (δ a : ℝ) (j : Fin n) (k : ℕ) :
    ∃ p : Polynomial ℝ, ∀ u : ℝ,
      realJet (k + 1) (fun u : ℝ =>
          ((b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ)) u
        = ((p.eval u * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.C (-((x j - b j) * (2 * δ ^ 2))) *
      (Polynomial.X - Polynomial.C a), fun u => ?_⟩
    rw [realJet_succ_eq]
    change deriv (fun v : ℝ =>
      ((b j + (x j - b j) * Real.exp (-(δ * (v - a)) ^ 2) : ℝ) : ℂ)) u = _
    have h := hasDerivAt_ofReal (hasDerivAt_add (hasDerivAt_const u (b j))
      (hasDerivAt_const_mul (x j - b j) (hasDerivAt_gauss δ a u)))
    rw [h.deriv]
    simp only [zero_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    ring
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := polynomial_derivative_exists p
    refine ⟨q - Polynomial.C (2 * δ ^ 2) * (Polynomial.X - Polynomial.C a) * p,
      fun u => ?_⟩
    rw [realJet_succ_eq, show realJet (k + 1) (fun u : ℝ =>
      ((b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ)) =
      fun v => ((p.eval v * Real.exp (-(δ * (v - a)) ^ 2) : ℝ) : ℂ) from funext hp]
    have h := hasDerivAt_ofReal (hasDerivAt_mul (hq u) (hasDerivAt_gauss δ a u))
    rw [h.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    ring

private theorem tendsto_pow_mul_exp_neg_sq (k : ℕ) :
    Tendsto (fun s : ℝ => s ^ k * Real.exp (-(s ^ 2))) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (pow_nonneg (by linarith) k)

private theorem tendsto_poly_mul_exp_neg_sq (p : Polynomial ℝ) :
    Tendsto (fun s : ℝ => p.eval s * Real.exp (-(s ^ 2))) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, add_mul, zero_add] using hp.add hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial, mul_assoc, mul_zero] using
      (tendsto_pow_mul_exp_neg_sq k).const_mul c

private theorem tendsto_poly_mul_gauss (p : Polynomial ℝ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    Tendsto (fun u : ℝ => p.eval u * Real.exp (-(δ * (u - a)) ^ 2)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun u : ℝ => δ * (u - a)) atTop atTop :=
    Tendsto.const_mul_atTop hδ
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id)
  have h := (tendsto_poly_mul_exp_neg_sq
    (p.comp (Polynomial.C a + Polynomial.C δ⁻¹ * Polynomial.X))).comp hcomp
  refine h.congr' (Eventually.of_forall fun u => ?_)
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  simp only [Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have harg : a + δ⁻¹ * (δ * (u - a)) = u := by
    field_simp
    ring
  rw [harg]

private theorem analyticAt_complex_exp (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun k => ((k.factorial : ℂ)⁻¹))
  have hp : p.radius = ⊤ := by
    apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
    · filter_upwards with k
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    · have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      convert hlim using 1
      funext k
      simp only [norm_inv, Complex.norm_natCast]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
  have hsum : p.sum = Complex.exp := by
    funext w
    have hw : w ∈ Metric.eball (0 : ℂ) p.radius := by simp [hp]
    have hs := (p.hasSum hw).tendsto_sum_nat
    have hs' : Tendsto (fun k : ℕ =>
        ∑ i ∈ Finset.range k, w ^ i / (i.factorial : ℂ)) atTop (𝓝 (p.sum w)) := by
      convert hs using 1
      funext k
      apply Finset.sum_congr rfl
      intro i _hi
      simp [p, smul_eq_mul, div_eq_mul_inv]
    have he : Tendsto (fun k : ℕ =>
        ∑ i ∈ Finset.range k, w ^ i / (i.factorial : ℂ)) atTop (𝓝 (Complex.exp w)) := by
      rw [Complex.exp]
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' w) ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hn : ‖(Complex.exp' w) k - (Complex.exp' w).lim‖ < ε := hN k hk
      simpa only [Complex.exp', dist_eq_norm] using hn
    exact tendsto_nhds_unique hs' he
  rw [← hsum]
  exact (p.hasFPowerSeriesOnBall (by simp [hp])).analyticAt_of_mem (by simp [hp])

private theorem analyticAt_expInterpolant_local {n : ℕ} (b x : Space n) (δ a : ℝ) (z : ℂ) :
    AnalyticAt ℂ (expInterpolant b x δ a) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  change AnalyticAt ℂ (fun w : ℂ =>
    (b j : ℂ) + ((x j - b j : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) * (w - a)) ^ 2)) z
  have h : AnalyticAt ℂ (fun w : ℂ => -((δ : ℂ) * (w - a)) ^ 2) z :=
    ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).pow 2).neg
  exact analyticAt_const.add (analyticAt_const.mul ((analyticAt_complex_exp _).comp h))

/-- An ordinary test of the exponential interpolant starting exactly at `S`, on the strip of
half width one, with the explicit real reference. -/
theorem exists_expInterpolant_test_at {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ) (a : ℝ)
    (N : ℕ) (S : ℝ) :
    ∃ O : OrdinaryTest n b N, O.value = expInterpolant b x δ a ∧ O.start = S ∧
      O.halfWidth = 1 ∧ O.domain = {z | S < z.re ∧ |z.im| < 1} ∧
      O.real_reference = fun u j => b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) := by
  have hre : IsOpen {z : ℂ | S < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have him : IsOpen {z : ℂ | |z.im| < 1} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨{ domain := {z | S < z.re ∧ |z.im| < 1}
            domain_open := hre.inter him
            value := expInterpolant b x δ a
            holomorphic := fun z _ => analyticAt_expInterpolant_local b x δ a z
            real_symmetric := fun z _ _ => expInterpolant_star b x δ a z
            start := S
            halfWidth := 1
            halfWidth_positive := one_pos
            forward_domain := fun z h₁ h₂ => ⟨h₁, h₂⟩
            real_reference := fun u j => b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2)
            real_agreement := fun u _ => expInterpolant_real b x δ a u
            return_to_germ := tendsto_expInterpolant b x hδ a
            slow_jets := by
              intro j r hr _
              obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
              obtain ⟨p, hp⟩ := realJet_reference b x δ a j k
              rw [show realJet (k + 1) (fun u : ℝ =>
                ((b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ)) =
                fun u => ((p.eval u * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ) from funext hp]
              have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
                (tendsto_poly_mul_gauss p hδ a)
              simpa [Function.comp_def] using h },
    rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.OneRateLayers.PathSupply
