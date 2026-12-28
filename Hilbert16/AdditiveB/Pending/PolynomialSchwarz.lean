import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Algebra.Polynomial.Div
/-! # Polynomials vanishing to a given order at the origin -/

noncomputable section

namespace Hilbert16.AdditiveB

/- Proof sketch. All coefficients below `J` vanish, so `P = X ^ J * Q` with
`Q := P /ₘ X ^ J` (`Polynomial.X_pow_dvd_iff`, `Polynomial.modByMonic_X_pow`-type facts, or directly
`Q := ∑ i ∈ P.support, C (P.coeff i) * X ^ (i - J)`). On the circle `‖h‖ = ϱ` we have
`‖Q.eval h‖ = ‖P.eval h‖ / ϱ ^ J ≤ M / ϱ ^ J`. `Q.eval` is entire, so by the maximum modulus principle
on the closed ball (`Complex.norm_le_of_forall_mem_frontier_norm_le` with
`Metric.frontier_closedBall`, `Polynomial.differentiable`) `‖Q.eval h‖ ≤ M / ϱ ^ J` for `‖h‖ ≤ ϱ`, and
`‖P.eval h‖ = ‖h‖ ^ J ‖Q.eval h‖ ≤ M (‖h‖ / ϱ) ^ J`. -/
/-- Schwarz's lemma for polynomials: a polynomial without coefficients below `X ^ J`, bounded by
`M` on the closed disk of radius `ϱ`, is at most `M (‖h‖ / ϱ) ^ J` there.
Source: `06-additive.tex:604–632`. -/
theorem norm_eval_le_of_coeff_eq_zero (P : Polynomial ℂ) (J : ℕ)
    (hP : ∀ j < J, P.coeff j = 0) {ϱ M : ℝ} (hϱ : 0 < ϱ)
    (hM : ∀ h : ℂ, ‖h‖ ≤ ϱ → ‖P.eval h‖ ≤ M) (h : ℂ) (hh : ‖h‖ ≤ ϱ) :
    ‖P.eval h‖ ≤ M * (‖h‖ / ϱ) ^ J := by
  let Q : Polynomial ℂ := P /ₘ Polynomial.X ^ J
  have hmonic : (Polynomial.X ^ J : Polynomial ℂ).Monic := Polynomial.monic_X_pow J
  have hdiv : Polynomial.X ^ J ∣ P := (Polynomial.X_pow_dvd_iff).2 hP
  have hmod : P %ₘ Polynomial.X ^ J = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).2 hdiv
  have hfactor : Polynomial.X ^ J * Q = P := by
    simpa [Q, hmod] using (Polynomial.modByMonic_add_div P (Polynomial.X ^ J))
  have heval (z : ℂ) : P.eval z = z ^ J * Q.eval z := by
    rw [← hfactor]
    simp [Polynomial.eval_mul]
  letI : AddCommGroup ℂ := Complex.instNormedAddCommGroup.toAddCommGroup
  letI : Module ℂ ℂ := RCLike.innerProductSpace.toModule
  have hQd : Differentiable ℂ Q.eval := by
    induction Q using Polynomial.induction_on' with
    | add P₁ P₂ hP₁ hP₂ =>
        simp only [Polynomial.eval_add]
        change Differentiable ℂ ((fun z : ℂ => P₁.eval z) + fun z => P₂.eval z)
        exact hP₁.add hP₂
    | monomial n a =>
        simp only [Polynomial.eval_monomial]
        exact (differentiable_id.pow n).const_mul a
  have hQdiff : DiffContOnCl ℂ Q.eval (Metric.ball 0 ϱ) := by
    exact hQd.differentiableOn.diffContOnCl_ball subset_rfl
  have hQfrontier : ∀ z ∈ Metric.sphere (0 : ℂ) ϱ, ‖Q.eval z‖ ≤ M / ϱ ^ J := by
    intro z hz
    have hzNorm : ‖z‖ = ϱ := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hPbound := hM z (hzNorm ▸ le_of_eq rfl)
    have hnorm : ‖P.eval z‖ = ϱ ^ J * ‖Q.eval z‖ := by
      rw [heval, norm_mul, norm_pow, hzNorm]
    apply (le_div_iff₀ (pow_pos hϱ J)).2
    rw [mul_comm, ← hnorm]
    exact hPbound
  have hQbound : ‖Q.eval h‖ ≤ M / ϱ ^ J := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hQdiff
    · intro z hz
      have hz' : z ∈ Metric.sphere (0 : ℂ) ϱ := by
        simpa only [frontier_ball (0 : ℂ) hϱ.ne'] using hz
      exact hQfrontier z hz'
    · rw [closure_ball (0 : ℂ) hϱ.ne']
      exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hh)
  calc
    ‖P.eval h‖ = ‖h‖ ^ J * ‖Q.eval h‖ := by rw [heval, norm_mul, norm_pow]
    _ ≤ ‖h‖ ^ J * (M / ϱ ^ J) :=
      mul_le_mul_of_nonneg_left hQbound (pow_nonneg (norm_nonneg h) J)
    _ = M * (‖h‖ / ϱ) ^ J := by
      rw [div_pow]
      field_simp

end Hilbert16.AdditiveB
