import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Nonvanishing of translated numerators with a nonzero state jet -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Filter
open scoped Topology

/-- A vanishing translated numerator makes the original rational field
locally constant wherever its denominator is nonzero. The moving-center
correction changes only this constant. Source: 09-subdivision.tex:407–419. -/
theorem rational_eventually_constant_of_translatedNumerator_eq_zero
    (N D : Polynomial ℝ) (c τ k : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hzero : translatedNumerator N D c σ τ k = 0) {z : ℝ} (hD : D.eval z ≠ 0) :
    (fun t : ℝ => N.eval t / D.eval t) =ᶠ[𝓝 z] (fun _ => τ * k) := by
  have hne : ∀ᶠ t in 𝓝 z, D.eval t ≠ 0 :=
    D.continuous.continuousAt.eventually_ne hD
  filter_upwards [hne] with t ht
  have h := congrArg (fun Q : Polynomial ℝ => Q.eval (σ * (t - c))) hzero
  simp only [translatedNumerator, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, eval_translatedPolynomial, Polynomial.eval_zero] at h
  have hcancel : c + σ * (σ * (t - c)) = t := by
    rcases hσ with rfl | rfl <;> ring
  rw [hcancel] at h
  apply (div_eq_iff ht).mpr
  rcases hσ with rfl | rfl <;> nlinarith [h]

/-- A nonzero state derivative of positive order rules out complete
cancellation by the moving-center correction, for either state sign.
Source: 09-subdivision.tex:407–419. -/
theorem translatedNumerator_ne_zero_of_jet (N D : Polynomial ℝ)
    (c τ k : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℝ} (hD : D.eval z ≠ 0)
    {n : ℕ} (hn : 0 < n)
    (hjet : iteratedDeriv n (fun t : ℝ => N.eval t / D.eval t) z ≠ 0) :
    translatedNumerator N D c σ τ k ≠ 0 := by
  intro hzero
  have hnear := rational_eventually_constant_of_translatedNumerator_eq_zero N D c τ k hσ hzero hD
  apply hjet
  rw [hnear.iteratedDeriv_eq n, iteratedDeriv_const, if_neg (ne_of_gt hn)]

#print axioms rational_eventually_constant_of_translatedNumerator_eq_zero
#print axioms translatedNumerator_ne_zero_of_jet

end Hilbert16.ScalarSubdivision
