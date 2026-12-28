import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.RationalJetNonvanishing
/-! # Stability of the lower inner jets under a small drift -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem finite_jet_lower_bound_of_close {m : ℕ} {c : ℝ} (v w : ℕ → ℂ)
    (hlower : c ≤ ∑ j ∈ Finset.range (m + 1), ‖v j‖)
    (hclose : ∑ j ∈ Finset.range (m + 1), ‖w j - v j‖ ≤ c / 2) :
    c / 2 ≤ ∑ j ∈ Finset.range (m + 1), ‖w j‖ := by
  have htriangle : ∑ j ∈ Finset.range (m + 1), ‖v j‖ ≤
      (∑ j ∈ Finset.range (m + 1), ‖w j‖) +
        ∑ j ∈ Finset.range (m + 1), ‖w j - v j‖ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := norm_add_le (v j - w j) (w j)
    rw [sub_add_cancel, norm_sub_rev] at h
    linarith
  linarith

theorem linear_drift_jet_bound (β z : ℂ) {H : ℝ} (hz : ‖z‖ ≤ H) (j : ℕ) :
    ‖iteratedDeriv j (fun w : ℂ => β * w) z‖ ≤ ‖β‖ * (H + 1) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
  split_ifs with hzero hone
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz.trans (by linarith)) (norm_nonneg β)
  · rw [mul_one]
    have hH : 0 ≤ H := (norm_nonneg z).trans hz
    nlinarith [norm_nonneg β]
  · rw [mul_zero, norm_zero]
    have hH : 0 ≤ H := (norm_nonneg z).trans hz
    positivity

/-- The whole lower jet sum changes by at most the linear-drift budget
plus the analytic remainder's jet budget.
Source: 09-subdivision.tex:499–510. -/
theorem inner_perturbation_jet_distance (n : ℕ) (P : Polynomial ℂ)
    (E : ℂ → ℂ) (β z : ℂ) {H η : ℝ} (hz : ‖z‖ ≤ H)
    (hE : ContDiffAt ℂ n E z)
    (hsmall : ∑ j ∈ Finset.range (n + 1), ‖iteratedDeriv j E z‖ ≤ η) :
    ∑ j ∈ Finset.range (n + 1),
      ‖iteratedDeriv j (fun w => P.eval w + E w - β * w) z -
        iteratedDeriv j (fun w => P.eval w) z‖ ≤
          η + (n + 1 : ℕ) * (‖β‖ * (H + 1)) := by
  have hjet (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      iteratedDeriv j (fun w => P.eval w + E w - β * w) z -
        iteratedDeriv j (fun w => P.eval w) z =
          iteratedDeriv j E z - iteratedDeriv j (fun w : ℂ => β * w) z := by
    have hEj : ContDiffAt ℂ j E z :=
      hE.of_le (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hlinear : ContDiffAt ℂ j (fun w : ℂ => β * w) z :=
      contDiffAt_const.mul contDiffAt_id
    rw [iteratedDeriv_fun_sub (((contDiff_eval P j).contDiffAt).add hEj)
      hlinear,
      iteratedDeriv_fun_add (contDiff_eval P j).contDiffAt hEj]
    ring
  have hbound : ∑ j ∈ Finset.range (n + 1),
      ‖iteratedDeriv j (fun w => P.eval w + E w - β * w) z -
        iteratedDeriv j (fun w => P.eval w) z‖ ≤
      ∑ j ∈ Finset.range (n + 1),
        (‖iteratedDeriv j E z‖ + ‖β‖ * (H + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [hjet j hj]
    exact (norm_sub_le _ _).trans
      (add_le_add (le_refl _) (linear_drift_jet_bound β z hz j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  linarith

/-- The compact lower-order margin is chosen before the small slope and
remainder budgets. Source: 09-subdivision.tex:499–510. -/
theorem inner_polynomial_jet_lower_bound_stable
    (n : ℕ) (B κ H : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ d ∈ centeredCoefficientSet n B κ,
      ∀ t ∈ Icc (-H) H, ∀ (E : ℂ → ℂ) (β : ℂ) (η : ℝ),
        ContDiffAt ℂ n E (t : ℂ) →
        (∑ j ∈ Finset.range (n + 1), ‖iteratedDeriv j E (t : ℂ)‖ ≤ η) →
        η + (n + 1 : ℕ) * (‖β‖ * (H + 1)) ≤ c / 2 →
        c / 2 ≤ ∑ j ∈ Finset.range (n + 1),
          ‖iteratedDeriv j
            (fun w => (innerMonicPolynomial d).eval w + E w - β * w) (t : ℂ)‖ := by
  obtain ⟨c, hc, hbound⟩ := inner_polynomial_jet_lower_bound n B κ H hκ
  refine ⟨c, hc, fun d hd t ht E β η hE hsmall hbudget => ?_⟩
  apply finite_jet_lower_bound_of_close _ _ (hbound d hd t ht)
  have htH : ‖(t : ℂ)‖ ≤ H := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr ht
  exact (inner_perturbation_jet_distance n (innerMonicPolynomial d) E β (t : ℂ)
    htH hE hsmall).trans hbudget

#print axioms finite_jet_lower_bound_of_close
#print axioms linear_drift_jet_bound
#print axioms inner_perturbation_jet_distance
#print axioms inner_polynomial_jet_lower_bound_stable

end Hilbert16.ScalarSubdivision
