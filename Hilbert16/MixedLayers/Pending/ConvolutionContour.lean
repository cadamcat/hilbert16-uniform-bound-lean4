import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Pending.NormalizedCircle
/-!
# Contour representation of the ordered exponential convolution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem norm_radius_le_of_not_mem_ball {z : ℂ} {R : ℝ}
    (hz : z ∉ Metric.ball 0 R) : R ≤ ‖z‖ := by
  have hnot : ¬ ‖z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  exact le_of_not_gt hnot

private theorem add_ne_zero_of_norm_lt {z a : ℂ} {R : ℝ}
    (ha : ‖a‖ < R) (hz : R ≤ ‖z‖) : z + a ≠ 0 := by
  intro h
  have hz' : z = -a := add_eq_zero_iff_eq_neg.mp h
  have : ‖z‖ = ‖a‖ := by rw [hz', norm_neg]
  linarith

private theorem circleIntegral_inv_product_eq_zero {n : ℕ} (a : Fin n → ℂ) {R : ℝ}
    (h : ∀ j, ‖a j‖ < R) (hn : 2 ≤ n) :
    (∮ z in C(0, R), ∏ j, (z + a j)⁻¹) = 0 := by
  classical
  let j₀ : Fin n := ⟨0, by omega⟩
  have hR : 0 < R := (norm_nonneg (a j₀)).trans_lt (h j₀)
  let J : ℂ := ∮ z in C(0, R), ∏ j, (z + a j)⁻¹
  by_contra hJ
  have hJpos : 0 < ‖J‖ := norm_pos_iff.mpr hJ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 8 * Real.pi / ‖J‖ < N := exists_nat_gt (8 * Real.pi / ‖J‖)
  let S : ℝ := 2 * R + N + 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hSgeR : R ≤ S := by dsimp [S]; linarith [hR]
  have hSge2R : 2 * R ≤ S := by dsimp [S]; linarith
  have hSge2 : 2 ≤ S := by dsimp [S]; linarith [hR]
  have hSgeN : (N : ℝ) ≤ S := by dsimp [S]; linarith [hR]
  have hJlower : 8 * Real.pi < ‖J‖ * S := by
    have hN' : 8 * Real.pi < ‖J‖ * (N : ℝ) := by
      have := (div_lt_iff₀ hJpos).mp hN
      nlinarith [this]
    exact lt_of_lt_of_le hN' (mul_le_mul_of_nonneg_left hSgeN (norm_nonneg _))
  have hJlarge : 8 * Real.pi / S < ‖J‖ := (div_lt_iff₀ hS).2 (by nlinarith [hJlower])
  let F : ℂ → ℂ := fun z => ∏ j, (z + a j)⁻¹
  have hcont : ContinuousOn F (Metric.closedBall 0 S \ Metric.ball 0 R) := by
    dsimp [F]
    apply continuousOn_finsetProd Finset.univ
    intro j hj
    apply (continuousOn_id.add continuousOn_const).inv₀
    intro z hz
    exact add_ne_zero_of_norm_lt (h j) (norm_radius_le_of_not_mem_ball hz.2)
  have hd : ∀ z ∈ (Metric.ball 0 S \ Metric.closedBall 0 R) \ (∅ : Set ℂ),
      DifferentiableAt ℂ F z := by
    intro z hz
    have hznot : z ∉ Metric.ball 0 R := by
      intro hb
      exact hz.1.2 (Metric.ball_subset_closedBall hb)
    simpa only [F, Finset.prod_apply] using
      (DifferentiableAt.fun_finsetProd (u := Finset.univ)
        (f := fun j (w : ℂ) => (w + a j)⁻¹) (x := z) <| by
          intro j hj
          apply (differentiableAt_id.add_const _).inv
          exact add_ne_zero_of_norm_lt (h j) (norm_radius_le_of_not_mem_ball hznot))
  have hradial := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (c := (0 : ℂ)) (r := R) (R := S) hR hSgeR Set.countable_empty hcont hd
  have hJouter : (∮ z in C(0, S), F z) = J := by
    simpa [F, J] using hradial
  have hhalf : R ≤ S / 2 := by linarith [hSge2R]
  have hsmall : 2 / S ≤ 1 := (div_le_one hS).2 hSge2
  have hnorm : ∀ z ∈ Metric.sphere (0 : ℂ) S, ‖F z‖ ≤ (2 / S) ^ 2 := by
    intro z hz
    have hzNorm : ‖z‖ = S := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hfactor (j : Fin n) : ‖(z + a j)⁻¹‖ ≤ 2 / S := by
      have htri : ‖z‖ ≤ ‖z + a j‖ + ‖a j‖ := by
        calc
          ‖z‖ = ‖(z + a j) - a j‖ := by congr 1 <;> ring
          _ ≤ ‖z + a j‖ + ‖a j‖ := norm_sub_le _ _
      have hden : S / 2 ≤ ‖z + a j‖ := by
        have haj : ‖a j‖ < S / 2 := (h j).trans_le hhalf
        rw [hzNorm] at htri
        linarith
      rw [norm_inv]
      calc
        ‖z + a j‖⁻¹ ≤ (S / 2)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le (by positivity) hden
        _ = 2 / S := by field_simp [ne_of_gt hS]
    calc
      ‖F z‖ = ∏ j, ‖(z + a j)⁻¹‖ := by simp [F, norm_prod]
      _ ≤ ∏ _j : Fin n, (2 / S) := Finset.prod_le_prod₀
        (fun j _ => norm_nonneg ((z + a j)⁻¹)) (fun j _ => hfactor j)
      _ = (2 / S) ^ n := by simp [div_pow]
      _ ≤ (2 / S) ^ 2 := pow_le_pow_of_le_one (by positivity) hsmall hn
  have houter : ‖(∮ z in C(0, S), F z)‖ ≤ 8 * Real.pi / S := by
    calc
      ‖(∮ z in C(0, S), F z)‖ ≤ 2 * Real.pi * S * (2 / S) ^ 2 :=
        circleIntegral.norm_integral_le_of_norm_le_const hS.le hnorm
      _ = 8 * Real.pi / S := by field_simp [ne_of_gt hS]; ring
  have hJeq : ‖J‖ = ‖(∮ z in C(0, S), F z)‖ := by rw [← hJouter]
  have : ‖J‖ < ‖J‖ := by
    calc
      ‖J‖ = ‖(∮ z in C(0, S), F z)‖ := hJeq
      _ ≤ 8 * Real.pi / S := houter
      _ < ‖J‖ := hJlarge
  exact (lt_self_iff_false _).mp this

private theorem normalizedCircleIntegral_circleIntegral (R : ℝ) (f : ℂ → ℂ) :
    normalizedCircleIntegral R f = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), f z := by
  let c : ℝ := 2 * Real.pi
  let g (θ : ℝ) : ℂ := (circleMap 0 R θ * I) * f (circleMap 0 R θ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hz (t : ℝ) : circleMap 0 R (c * t) =
      (R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ)) := by
    dsimp [circleMap, c]
    rw [zero_add]
    congr 1
    congr 1
    push_cast
    ring
  have hswap : c • (∫ t in (0 : ℝ)..1, g (c * t)) =
      ∫ θ in (0 : ℝ)..c, g θ := by
    simpa [c, g, mul_comm] using
      (intervalIntegral.smul_integral_comp_mul_left
        (f := fun θ : ℝ => (circleMap 0 R θ * I) * f (circleMap 0 R θ))
        (a := 0) (b := 1) (c := c))
  have hparam : (∫ t in (0 : ℝ)..1, g (c * t)) =
      I * normalizedCircleIntegral R f := by
    calc
      _ = ∫ t in (0 : ℝ)..1,
          I * ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ)) *
            f ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ)))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp [g]
        rw [hz]
        ring
      _ = I * normalizedCircleIntegral R f := by
        simp only [normalizedCircleIntegral]
        rw [← intervalIntegral.integral_const_mul]
  have hcirc : (∮ z in C(0, R), f z) = (c * I) * normalizedCircleIntegral R f := by
    calc
      (∮ z in C(0, R), f z) = ∫ θ in (0 : ℝ)..c, g θ := by
        simp [circleIntegral, g, c, deriv_circleMap]
      _ = c • (∫ t in (0 : ℝ)..1, g (c * t)) := hswap.symm
      _ = (c * I) * normalizedCircleIntegral R f := by
        rw [hparam]
        simp [mul_assoc]
  have hcI : c * I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) I_ne_zero
  have hc_cast : (c : ℂ) = 2 * Real.pi := by
    dsimp [c]
    push_cast
    ring
  calc
    normalizedCircleIntegral R f = (c * I)⁻¹ * ((c * I) * normalizedCircleIntegral R f) := by
      rw [← mul_assoc, inv_mul_cancel₀ hcI, one_mul]
    _ = (c * I)⁻¹ * ∮ z in C(0, R), f z := by rw [← hcirc]
    _ = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), f z := by rw [hc_cast]

private theorem normalizedCircleIntegral_inv_product_eq_zero {n : ℕ}
    (a : Fin n → ℂ) {R : ℝ} (h : ∀ j, ‖a j‖ < R) (hn : 2 ≤ n) :
    normalizedCircleIntegral R (fun z => ∏ j, (z + a j)⁻¹) = 0 := by
  rw [normalizedCircleIntegral_circleIntegral, circleIntegral_inv_product_eq_zero a h hn]
  simp

private theorem exponentialConvolution_singleton_circle (a L : ℂ) {R : ℝ}
    (h : ‖a‖ < R) :
    normalizedCircleIntegral R (fun z => Complex.exp (z * L) * (z + a)⁻¹) =
      Complex.exp (-a * L) := by
  rw [normalizedCircleIntegral_circleIntegral]
  have hw : -a ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using h
  have hcont : ContinuousOn (fun z : ℂ => Complex.exp (z * L)) (Metric.closedBall 0 R) := by
    fun_prop
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) R \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z * L)) z := by
    intro z hz
    fun_prop
  have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (R := R) (c := (0 : ℂ)) (w := -a) (f := fun z : ℂ => Complex.exp (z * L))
    (s := (∅ : Set ℂ)) Set.countable_empty hw hcont hd
  simpa [smul_eq_mul, sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc] using hcauchy

private theorem interval_exp_convolution_formula (a s L : ℂ) (hsa : s + a ≠ 0) :
    L * (∫ t in (0 : ℝ)..1,
      Complex.exp (s * L * (1 - (t : ℂ))) * Complex.exp (-a * L * (t : ℂ))) =
        Complex.exp (s * L) * (1 - Complex.exp (-(s + a) * L)) / (s + a) := by
  by_cases hL : L = 0
  · subst L
    simp
  let q : ℂ := -(s + a) * L
  have hq : q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hsa) hL
  have hexp (t : ℝ) :
      Complex.exp (s * L * (1 - (t : ℂ))) * Complex.exp (-a * L * (t : ℂ)) =
        Complex.exp (s * L) * Complex.exp (q * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [q]
    ring
  have hint : (∫ t in (0 : ℝ)..1,
      Complex.exp (s * L * (1 - (t : ℂ))) * Complex.exp (-a * L * (t : ℂ))) =
      Complex.exp (s * L) * (∫ t in (0 : ℝ)..1, Complex.exp (q * (t : ℂ))) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, Complex.exp (s * L) * Complex.exp (q * (t : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hexp t
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hqint : (∫ t in (0 : ℝ)..1, Complex.exp (q * (t : ℂ))) =
      (Complex.exp q - 1) / q := by
    have D : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (q * y) / q)
        (Complex.exp (q * x)) x := by
      intro x
      conv => congr
      rw [← mul_div_cancel_right₀ (Complex.exp (q * x)) hq]
      apply ((Complex.hasDerivAt_exp _).comp x _).div_const q
      simpa only [mul_one] using!
        ((hasDerivAt_id (x : ℂ)).const_mul _).comp_ofReal
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => Complex.exp (q * x) / q)
      (f' := fun x : ℝ => Complex.exp (q * x)) (fun x _ => D x)
      (by exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (q * x))).intervalIntegrable 0 1)
    have hformula : (∫ t in (0 : ℝ)..1, Complex.exp (q * (t : ℂ))) =
        Complex.exp q / q - 1 / q := by
      simpa using hFTC
    rw [hformula]
    field_simp [hq]
  calc
    _ = L * (Complex.exp (s * L) * ((Complex.exp q - 1) / q)) := by rw [hint, hqint]
    _ = Complex.exp (s * L) * (1 - Complex.exp (-(s + a) * L)) / (s + a) := by
      dsimp [q]
      field_simp [hL, hsa]
      ring

/- Proof sketch. Rewrite with `normalizedCircleIntegral_eq`. Induction on `r`, for all
`a`, `L`, `radius`. Base: `conv [a₀] L = exp (-a₀ L)` is the Cauchy integral formula for
`exp (z L)` at `-a₀` (`two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`).
Step `a = Fin.cons a₀ b` (`List.ofFn_succ`, so the recursive clause applies):
`conv a L = L * ∫ t in 0..1, exp (-a₀ L t) * conv b (L (1 - t))`; insert the hypothesis for
`b` (same radius), swap the two integrals (continuous integrand on a compact product;
`intervalIntegral_integral_swap` or `MeasureTheory.integral_prod`), and use
`L * ∫ t in 0..1, exp (s L (1 - t) - a₀ L t) = exp (s L) * (1 - exp (-(s + a₀) L)) / (s + a₀)` for
`s + a₀ ≠ 0` (on the circle). The remaining term is `-exp (-a₀ L)` times
`∮ ∏ (s + a j)⁻¹`, which is zero: it is independent of the radius beyond all costs
(`circleIntegral_eq_of_differentiable_on_annulus_off_countable`) and `O(R⁻¹)` since there
are at least two factors (`circleIntegral.norm_integral_le_of_norm_le_const`). -/
/-- Contour representation of the ordered convolution: on a circle enclosing
all costs, `conv a L = (2πi)⁻¹ ∮ exp (s L) ∏ (s + a_j)⁻¹ ds`.
Source: `08-mixed.tex:345–356`. -/
theorem exponentialConvolution_eq_circleIntegral (r : ℕ) (a : Fin (r + 1) → ℂ) (L : ℂ)
    (radius : ℝ) (h : ∀ j, ‖a j‖ < radius) :
    exponentialConvolution (List.ofFn a) L =
      normalizedCircleIntegral radius (fun s => Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) := by
  induction r generalizing L radius with
  | zero =>
      simpa [exponentialConvolution] using
        (exponentialConvolution_singleton_circle (a 0) L (h 0)).symm
  | succ r ih =>
      let b : Fin (r + 1) → ℂ := fun j => a j.succ
      let b' : Fin r → ℂ := fun j => b j.succ
      have hb : ∀ j, ‖b j‖ < radius := fun j => h j.succ
      have hlist : List.ofFn a = a 0 :: List.ofFn b := by
        simpa [b] using (List.ofFn_succ a)
      have htail : List.ofFn b = b 0 :: List.ofFn b' := by simp [b']
      have ihb (x : ℂ) := ih b x radius hb
      have hrec : exponentialConvolution (List.ofFn a) L =
          L * (∫ t in (0 : ℝ)..1, Complex.exp (-a 0 * (L * (t : ℂ))) *
            exponentialConvolution (List.ofFn b) (L * (1 - (t : ℂ)))) := by
        rw [hlist, htail]
        rfl
      have hR : 0 < radius := (norm_nonneg (a 0)).trans_lt (h 0)
      let z (u : ℝ) : ℂ := (radius : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * I * (u : ℂ))
      have hz_norm (u : ℝ) : ‖z u‖ = radius := by
        have heq : 2 * (Real.pi : ℂ) * I * (u : ℂ) =
            ((2 * Real.pi * u : ℝ) : ℂ) * I := by push_cast; ring
        have hnormexp : ‖Complex.exp (2 * (Real.pi : ℂ) * I * (u : ℂ))‖ = 1 := by
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        calc
          ‖z u‖ = |radius| * ‖Complex.exp (2 * (Real.pi : ℂ) * I * (u : ℂ))‖ := by
            simp [z, norm_mul]
          _ = radius := by rw [hnormexp, mul_one, abs_of_pos hR]
      let Q (u : ℝ) : ℂ := ∏ j, (z u + b j)⁻¹
      have hzc : Continuous z := by fun_prop
      have hQcont : ContinuousOn Q (Set.Icc (0 : ℝ) 1) := by
        dsimp [Q]
        apply continuousOn_finsetProd Finset.univ
        intro j hj
        apply (hzc.continuousOn.add continuousOn_const).inv₀
        intro u hu
        exact add_ne_zero_of_norm_lt (hb j) (by rw [hz_norm])
      let G : ℝ → ℝ → ℂ := fun t u =>
        L * Complex.exp (-a 0 * (L * (t : ℂ))) *
          (z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u)
      have hQpair : ContinuousOn (fun p : ℝ × ℝ => Q p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        apply hQcont.comp continuous_snd.continuousOn
        intro p hp
        exact hp.2
      have hzpair : ContinuousOn (fun p : ℝ × ℝ => z p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        apply hzc.continuousOn.comp continuous_snd.continuousOn
        intro p hp
        exact hp.2
      have hGfirst : ContinuousOn
          (fun p : ℝ × ℝ => L * Complex.exp (-a 0 * (L * (p.1 : ℂ))))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by fun_prop
      have hfst : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by fun_prop
      have htime : ContinuousOn (fun p : ℝ × ℝ => 1 - (p.1 : ℂ))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.sub hfst
      have harg : ContinuousOn (fun p : ℝ × ℝ =>
          z p.2 * (L * (1 - (p.1 : ℂ))))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        exact hzpair.mul (continuousOn_const.mul htime)
      have hexp : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (z p.2 * (L * (1 - (p.1 : ℂ)))))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        exact continuous_exp.continuousOn.comp harg (fun _ _ => Set.mem_univ _)
      have hGsecond : ContinuousOn
          (fun p : ℝ × ℝ => z p.2 *
            Complex.exp (z p.2 * (L * (1 - (p.1 : ℂ)))) * Q p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        exact (hzpair.mul hexp).mul hQpair
      have hGcont : ContinuousOn (Function.uncurry G)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        change ContinuousOn (fun p : ℝ × ℝ =>
          (L * Complex.exp (-a 0 * (L * (p.1 : ℂ)))) *
            (z p.2 * Complex.exp (z p.2 * (L * (1 - (p.1 : ℂ)))) * Q p.2)) _
        exact hGfirst.mul hGsecond
      have hGint : MeasureTheory.IntegrableOn (Function.uncurry G)
          (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
        apply (hGcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        apply Set.prod_mono
        · simpa [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
            (Set.Ioc_subset_Icc_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1)
        · simpa [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
            (Set.Ioc_subset_Icc_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1)
      have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := G) hGint
      have hleftIH : exponentialConvolution (List.ofFn a) L =
          L * (∫ t in (0 : ℝ)..1, Complex.exp (-a 0 * (L * (t : ℂ))) *
            normalizedCircleIntegral radius (fun s =>
              Complex.exp (s * (L * (1 - (t : ℂ)))) * ∏ j, (s + b j)⁻¹)) := by
        rw [hrec]
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        change Complex.exp (-a 0 * (L * (t : ℂ))) *
          exponentialConvolution (List.ofFn b) (L * (1 - (t : ℂ))) =
          Complex.exp (-a 0 * (L * (t : ℂ))) *
            normalizedCircleIntegral radius (fun s =>
              Complex.exp (s * (L * (1 - (t : ℂ)))) * ∏ j, (s + b j)⁻¹)
        rw [ihb (L * (1 - (t : ℂ)))]
      have hparam (t : ℝ) :
          normalizedCircleIntegral radius (fun s =>
            Complex.exp (s * (L * (1 - (t : ℂ)))) * ∏ j, (s + b j)⁻¹) =
          ∫ u in (0 : ℝ)..1,
            z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u := by
        simp only [normalizedCircleIntegral]
        apply intervalIntegral.integral_congr
        intro u hu
        simp [z, Q, mul_assoc]
      have hcombine :
          L * (∫ t in (0 : ℝ)..1,
            Complex.exp (-a 0 * (L * (t : ℂ))) *
              (∫ u in (0 : ℝ)..1,
                z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u)) =
          ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, G t u := by
        calc
          _ = ∫ t in (0 : ℝ)..1, L *
                (Complex.exp (-a 0 * (L * (t : ℂ))) *
                  (∫ u in (0 : ℝ)..1,
                    z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u)) := by
              rw [intervalIntegral.integral_const_mul]
          _ = ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, G t u := by
              apply intervalIntegral.integral_congr
              intro t ht
              calc
                _ = (L * Complex.exp (-a 0 * (L * (t : ℂ)))) *
                    (∫ u in (0 : ℝ)..1,
                      z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u) := by ring
                _ = ∫ u in (0 : ℝ)..1,
                    (L * Complex.exp (-a 0 * (L * (t : ℂ)))) *
                      (z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u) := by
                    rw [intervalIntegral.integral_const_mul]
                _ = ∫ u in (0 : ℝ)..1, G t u := by
                    apply intervalIntegral.integral_congr
                    intro u hu
                    dsimp [G]
      have hleftFubini : exponentialConvolution (List.ofFn a) L =
          ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G t u := by
        calc
          _ = L * (∫ t in (0 : ℝ)..1,
              Complex.exp (-a 0 * (L * (t : ℂ))) *
                (∫ u in (0 : ℝ)..1,
                  z u * Complex.exp (z u * (L * (1 - (t : ℂ)))) * Q u)) := by
                rw [hleftIH]
                congr 1
                apply intervalIntegral.integral_congr
                intro t ht
                exact congrArg (fun x : ℂ =>
                  Complex.exp (-a 0 * (L * (t : ℂ))) * x) (hparam t)
          _ = ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, G t u := hcombine
          _ = ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G t u := hswap
      have hden (u : ℝ) : z u + a 0 ≠ 0 :=
        add_ne_zero_of_norm_lt (h 0) (by rw [hz_norm])
      have hinner (u : ℝ) :
          (∫ t in (0 : ℝ)..1, G t u) = z u * Q u *
            (Complex.exp (z u * L) *
              (1 - Complex.exp (-(z u + a 0) * L)) / (z u + a 0)) := by
        calc
          _ = ∫ t in (0 : ℝ)..1, z u * Q u *
              (L * (Complex.exp (z u * L * (1 - (t : ℂ))) *
                Complex.exp (-a 0 * L * (t : ℂ)))) := by
                apply intervalIntegral.integral_congr
                intro t ht
                dsimp [G]
                rw [show z u * (L * (1 - (t : ℂ))) =
                  z u * L * (1 - (t : ℂ)) by ring]
                rw [show -a 0 * (L * (t : ℂ)) = -a 0 * L * (t : ℂ) by ring]
                ring
          _ = z u * Q u * (∫ t in (0 : ℝ)..1,
              L * (Complex.exp (z u * L * (1 - (t : ℂ))) *
                Complex.exp (-a 0 * L * (t : ℂ)))) := by
                rw [intervalIntegral.integral_const_mul]
          _ = z u * Q u * (L * (∫ t in (0 : ℝ)..1,
              Complex.exp (z u * L * (1 - (t : ℂ))) *
                Complex.exp (-a 0 * L * (t : ℂ)))) := by
                have hint : (∫ t in (0 : ℝ)..1,
                    L * (Complex.exp (z u * L * (1 - (t : ℂ))) *
                      Complex.exp (-a 0 * L * (t : ℂ)))) =
                    L * (∫ t in (0 : ℝ)..1,
                      Complex.exp (z u * L * (1 - (t : ℂ))) *
                        Complex.exp (-a 0 * L * (t : ℂ))) := by
                  exact intervalIntegral.integral_const_mul L _
                exact congrArg (fun x : ℂ => z u * Q u * x) hint
          _ = z u * Q u *
              (Complex.exp (z u * L) *
                (1 - Complex.exp (-(z u + a 0) * L)) / (z u + a 0)) := by
                exact congrArg (fun x : ℂ => z u * Q u * x)
                  (interval_exp_convolution_formula (a 0) (z u) L (hden u))
      have hswapped : exponentialConvolution (List.ofFn a) L =
          ∫ u in (0 : ℝ)..1, z u * Q u *
            (Complex.exp (z u * L) *
              (1 - Complex.exp (-(z u + a 0) * L)) / (z u + a 0)) := by
        calc
          _ = ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G t u := hleftFubini
          _ = _ := by
            apply intervalIntegral.integral_congr
            intro u hu
            change (∫ t in (0 : ℝ)..1, G t u) = z u * Q u *
              (Complex.exp (z u * L) *
                (1 - Complex.exp (-(z u + a 0) * L)) / (z u + a 0))
            exact hinner u
      have hcancel (u : ℝ) :
          Complex.exp (z u * L) * Complex.exp (-(z u + a 0) * L) =
            Complex.exp (-a 0 * L) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have hsplit (u : ℝ) :
          z u * Q u * (Complex.exp (z u * L) *
            (1 - Complex.exp (-(z u + a 0) * L)) / (z u + a 0)) =
          z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u -
            Complex.exp (-a 0 * L) * (z u * (z u + a 0)⁻¹ * Q u) := by
        rw [div_eq_mul_inv, mul_sub, hcancel]
        ring
      have hheadcont : ContinuousOn (fun u : ℝ => (z u + a 0)⁻¹)
          (Set.Icc (0 : ℝ) 1) := by
        apply (hzc.continuousOn.add continuousOn_const).inv₀
        intro u hu
        exact hden u
      have hmainexp : ContinuousOn (fun u : ℝ => Complex.exp (z u * L))
          (Set.Icc (0 : ℝ) 1) := by
        exact continuous_exp.continuousOn.comp
          (hzc.continuousOn.mul continuousOn_const) (fun _ _ => Set.mem_univ _)
      have hmaincont : ContinuousOn
          (fun u : ℝ => z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u)
          (Set.Icc (0 : ℝ) 1) := by
        exact ((hzc.continuousOn.mul hmainexp).mul hheadcont).mul hQcont
      have hratcont : ContinuousOn
          (fun u : ℝ => z u * (z u + a 0)⁻¹ * Q u)
          (Set.Icc (0 : ℝ) 1) := by
        exact (hzc.continuousOn.mul hheadcont).mul hQcont
      have hsecondcont : ContinuousOn
          (fun u : ℝ => Complex.exp (-a 0 * L) *
            (z u * (z u + a 0)⁻¹ * Q u))
          (Set.Icc (0 : ℝ) 1) := continuousOn_const.mul hratcont
      have hmainint : IntervalIntegrable
          (fun u : ℝ => z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u)
          MeasureTheory.volume 0 1 := hmaincont.intervalIntegrable_of_Icc (by norm_num)
      have hsecondint : IntervalIntegrable
          (fun u : ℝ => Complex.exp (-a 0 * L) *
            (z u * (z u + a 0)⁻¹ * Q u)) MeasureTheory.volume 0 1 :=
        hsecondcont.intervalIntegrable_of_Icc (by norm_num)
      have hprod (s : ℂ) :
          ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹ =
            (s + a 0)⁻¹ * ∏ j : Fin (r + 1), (s + b j)⁻¹ := by
        rw [Fin.prod_univ_succ]
      have hmainCircle :
          normalizedCircleIntegral radius
              (fun s => Complex.exp (s * L) * ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹) =
            ∫ u in (0 : ℝ)..1,
              z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u := by
        simp only [normalizedCircleIntegral]
        apply intervalIntegral.integral_congr
        intro u hu
        change z u * (Complex.exp (z u * L) *
            ∏ j : Fin (r + 1 + 1), (z u + a j)⁻¹) =
          z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u
        rw [hprod (z u)]
        simp [z, Q, mul_assoc]
      have hratCircle :
          normalizedCircleIntegral radius
              (fun s => ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹) =
            ∫ u in (0 : ℝ)..1, z u * (z u + a 0)⁻¹ * Q u := by
        simp only [normalizedCircleIntegral]
        apply intervalIntegral.integral_congr
        intro u hu
        change z u * ∏ j : Fin (r + 1 + 1), (z u + a j)⁻¹ =
          z u * (z u + a 0)⁻¹ * Q u
        rw [hprod (z u)]
        simp [z, Q, mul_assoc]
      have hratzero :
          normalizedCircleIntegral radius
              (fun s => ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹) = 0 :=
        normalizedCircleIntegral_inv_product_eq_zero a h (by omega)
      have hsplitCircle :
          ∫ u in (0 : ℝ)..1,
              z u * Q u * (Complex.exp (z u * L) *
                (1 - Complex.exp (-(z u + a 0) * L)) / (z u + a 0)) =
            normalizedCircleIntegral radius
                (fun s => Complex.exp (s * L) *
                  ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹) := by
        calc
          _ = ∫ u in (0 : ℝ)..1,
              z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u -
                Complex.exp (-a 0 * L) * (z u * (z u + a 0)⁻¹ * Q u) := by
                apply intervalIntegral.integral_congr
                intro u hu
                exact hsplit u
          _ = (∫ u in (0 : ℝ)..1,
                z u * Complex.exp (z u * L) * (z u + a 0)⁻¹ * Q u) -
              (∫ u in (0 : ℝ)..1,
                Complex.exp (-a 0 * L) * (z u * (z u + a 0)⁻¹ * Q u)) :=
                intervalIntegral.integral_sub hmainint hsecondint
          _ = normalizedCircleIntegral radius
                (fun s => Complex.exp (s * L) *
                  ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹) -
              Complex.exp (-a 0 * L) *
                normalizedCircleIntegral radius
                  (fun s => ∏ j : Fin (r + 1 + 1), (s + a j)⁻¹) := by
                rw [intervalIntegral.integral_const_mul, ← hmainCircle, ← hratCircle]
          _ = _ := by rw [hratzero]; simp
      exact hswapped.trans hsplitCircle

end Hilbert16.MixedLayers
