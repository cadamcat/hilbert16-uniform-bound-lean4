import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Pi
import Hilbert16.Preparation.Statements
/-!
# Analytic Hadamard factorization

Shifting a convergent multilinear series gives an analytic linear-map-valued
factor. Consequently, an analytic function vanishing at the origin is a sum
of coordinate functions multiplied by analytic functions.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology BigOperators

/-- An analytic function differs from its value at the origin by an analytic linear factor. -/
theorem AnalyticAt.exists_analyticLinearFactor {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    ∃ G : Space n → (Space n →L[ℝ] ℝ), AnalyticAt ℝ G 0 ∧
      ∀ᶠ x in 𝓝 (0 : Space n), f x = f 0 + G x x := by
  obtain ⟨p, hp⟩ := hf
  have hshift : 0 < p.shift.radius := by
    simpa only [FormalMultilinearSeries.radius_shift] using hp.radius_pos
  have hG := p.shift.hasFPowerSeriesOnBall hshift
  have hrestore : p.shift.unshift (f 0) = p := by
    funext k
    cases k with
    | zero =>
        apply ContinuousMultilinearMap.ext
        intro v
        change f 0 = p 0 v
        exact (hp.coeff_zero v).symm
    | succ k =>
        exact (continuousMultilinearCurryRightEquiv' ℝ k (Space n) ℝ).symm_apply_apply (p (k + 1))
  have hF := hG.unshift (z := f 0)
  rw [hrestore] at hF
  refine ⟨p.shift.sum, hG.analyticAt, ?_⟩
  filter_upwards [hp.eventually_hasSum_sub, hF.eventually_hasSum_sub] with x hx hFx
  simpa only [sub_zero] using hx.unique hFx

/-- Every analytic function vanishing at the origin is an analytic combination of coordinates. -/
theorem AnalyticAt.exists_coordinateFactors {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) :
    ∃ g : Fin n → Space n → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
      ∀ᶠ x in 𝓝 (0 : Space n), f x = ∑ i, x i * g i x := by
  obtain ⟨G, hG, hfactor⟩ := AnalyticAt.exists_analyticLinearFactor hf
  let e : Fin n → Space n := fun i j => if i = j then 1 else 0
  let g : Fin n → Space n → ℝ := fun i x => G x (e i)
  refine ⟨g, ?_, ?_⟩
  · intro i
    exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).analyticAt _).comp (f := G) hG
  · filter_upwards [hfactor] with x hx
    rw [hx, hf0, zero_add]
    simpa only [g, e, smul_eq_mul, ContinuousLinearMap.coe_coe] using
      (G x).toLinearMap.pi_apply_eq_sum_univ x

end Hilbert16.Preparation
