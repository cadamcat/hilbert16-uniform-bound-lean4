import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
/-!
# Second-order Taylor formula with integral remainder
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Set Metric MeasureTheory

/-
Proof sketch:
`f` is analytic on the disc, so `f`, `f'`, `f''` are differentiable there (`AnalyticOnNhd.deriv`).
Put `γ(t) = f(t u) + (1 - t) u f'(t u)` for real `t`; for `t ∈ [0,1]`, `t u ∈ ball 0 R`, and
`γ'(t) = u f'(t u) - u f'(t u) + (1 - t) u² f''(t u)` (chain rule along `t ↦ t u`,
`HasDerivAt.comp_ofReal`-style). FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, the
derivative being continuous on `[0,1]`) gives `γ(1) - γ(0) = f(u) - f(0) - u f'(0) =
u² ∫₀¹ (1 - t) f''(t u) dt` (`intervalIntegral.integral_const_mul`).
-/

private lemma mem_ball_segment {R : ℝ} {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * u ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hu ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hu

private lemma hasDerivAt_real_mul (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
  have h1 : HasDerivAt (fun z : ℂ => z * u) u (t : ℂ) := hasDerivAt_mul_const u
  exact HasDerivAt.comp_ofReal h1

private lemma hasDerivAt_along_ray {R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) {u : ℂ} {t : ℝ}
    (ht : (t : ℂ) * u ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun s : ℝ => f ((s : ℂ) * u)) (deriv f ((t : ℂ) * u) * u) t := by
  have hpath := hasDerivAt_real_mul u t
  have hF := HasDerivAt.complexToReal_fderiv
    ((hf ((t : ℂ) * u) ht).differentiableAt.hasDerivAt)
  exact HasFDerivAt.comp_hasDerivAt t hF hpath

private lemma hasDerivAt_one_sub (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
  have hreal := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
  simp only [zero_sub] at hreal
  have h := hreal.ofReal_comp
  simpa [Complex.ofReal_neg, Complex.ofReal_one] using h

private lemma hasDerivAt_taylor_gamma {R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) {u : ℂ} (hu : u ∈ ball (0 : ℂ) R)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => f ((s : ℂ) * u) +
        ((1 - s : ℝ) : ℂ) * (u * deriv f ((s : ℂ) * u)))
      (u ^ 2 * (((1 - t : ℝ) : ℂ) * deriv (deriv f) ((t : ℂ) * u))) t := by
  have hmem := mem_ball_segment hu ht
  have hA := hasDerivAt_along_ray hf hmem
  have hψ := hasDerivAt_along_ray hf.deriv hmem
  have hc := hasDerivAt_one_sub t
  convert hA.add (hc.mul (hψ.const_mul u)) using 1
  ring

/-- Taylor's formula of order two with integral remainder on a disc. -/
theorem taylor_two_integral {R : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) :
    f u = f 0 + u * deriv f 0 +
      u ^ 2 * ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * deriv (deriv f) ((t : ℂ) * u) := by
  set γ : ℝ → ℂ := fun s =>
    f ((s : ℂ) * u) + ((1 - s : ℝ) : ℂ) * (u * deriv f ((s : ℂ) * u)) with hγ
  set γ' : ℝ → ℂ := fun s =>
    u ^ 2 * (((1 - s : ℝ) : ℂ) * deriv (deriv f) ((s : ℂ) * u)) with hγ'
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' s) s := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    rw [hγ, hγ']
    exact hasDerivAt_taylor_gamma hf hu s hs
  have hint : IntervalIntegrable γ' volume 0 1 := by
    rw [hγ']
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · have hcoeff : Continuous (fun s : ℝ => ((1 - s : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
      exact hcoeff.continuousOn
    · have hpath : Continuous (fun s : ℝ => (s : ℂ) * u) :=
        Complex.continuous_ofReal.mul continuous_const
      exact (hf.deriv.deriv.continuousOn).comp hpath.continuousOn
        (fun s hs => mem_ball_segment hu hs)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hpull :
      (∫ s in (0 : ℝ)..1, γ' s) =
        u ^ 2 * ∫ s in (0 : ℝ)..1,
          ((1 - s : ℝ) : ℂ) * deriv (deriv f) ((s : ℂ) * u) := by
    rw [hγ']
    exact intervalIntegral.integral_const_mul (u ^ 2) _
  have h1 : γ 1 = f u := by
    rw [hγ]
    dsimp
    simp
  have h0 : γ 0 = f 0 + u * deriv f 0 := by
    rw [hγ]
    dsimp
    simp
  have hrec : f u = γ 0 + (γ 1 - γ 0) := by
    rw [h1]
    ring
  rw [hrec, ← hFTC, hpull, h0]

end Hilbert16.BoxKernels
