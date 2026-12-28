import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Hilbert16.ScalarSubdivision.CauchyJetBounds
/-! # Bounded analytic Taylor remainders on fixed disks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter
open scoped Topology

def complexTaylorSum (F : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m, (iteratedDeriv k F 0 / (k.factorial : ℂ)) * z ^ k

theorem complexTaylorSum_analytic (F : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (complexTaylorSum F m) z := by
  unfold complexTaylorSum
  exact Finset.analyticAt_fun_sum _ (fun k _ => by fun_prop)

/-- Taylor division gives an analytic quotient on the entire original
disk, including the removable singularity at its center.
Source: 09-subdivision.tex:411–419. -/
theorem analytic_taylor_remainder {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) (m : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 R) ∧
      ∀ z, F z = complexTaylorSum F m z + z ^ m * H z := by
  obtain ⟨H, hH0, hH⟩ := (hF 0 (Metric.mem_ball_self hR)).exists_eq_sum_add_pow_mul m
  have heq (z : ℂ) : F z = complexTaylorSum F m z + z ^ m * H z := by
    convert hH z using 1
    simp only [complexTaylorSum, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨H, ?_, heq⟩
  intro z hz
  by_cases hzero : z = 0
  · simpa only [hzero] using hH0
  · have hquot : AnalyticAt ℂ
        (fun w => (F w - complexTaylorSum F m w) / w ^ m) z :=
      ((hF z hz).sub (complexTaylorSum_analytic F m z)).div
        (analyticAt_id.pow m) (pow_ne_zero _ hzero)
    apply hquot.congr
    filter_upwards [eventually_ne_nhds hzero] with w hw
    rw [div_eq_iff (pow_ne_zero m hw)]
    linear_combination heq w

/-- A fixed smaller disk bounds the quotient uniformly in the original
supremum bound. Source: 09-subdivision.tex:411–419,487–493. -/
theorem bounded_analytic_taylor_remainder {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖F z‖ ≤ M) (m : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 R) ∧
      (∀ z, F z = complexTaylorSum F m z + z ^ m * H z) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2),
        ‖H z‖ ≤ (m + 1 : ℕ) * M / (R / 2) ^ m := by
  obtain ⟨H, hH, heq⟩ := analytic_taylor_remainder hR hF m
  have hρ : 0 < R / 2 := half_pos hR
  have hsub : Metric.closedBall (0 : ℂ) (R / 2) ⊆ Metric.ball 0 R := by
    intro z hz
    exact (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  have hcoeff (k : ℕ) :
      ‖iteratedDeriv k F 0‖ ≤ (k.factorial : ℝ) * M / (R / 2) ^ k :=
    cauchy_state_jet_bound hF hbound hρ (by simpa using hρ) k
  have hsphere (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) (R / 2)) :
      ‖H z‖ ≤ (m + 1 : ℕ) * M / (R / 2) ^ m := by
    have hnorm : ‖z‖ = R / 2 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hterm (k : ℕ) :
        ‖(iteratedDeriv k F 0 / (k.factorial : ℂ)) * z ^ k‖ ≤ M := by
      rw [norm_mul, norm_div, norm_natCast, norm_pow, hnorm]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k.factorial : ℝ) from by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg hρ.le k)
      rw [div_mul_cancel₀ _ (pow_ne_zero k (ne_of_gt hρ))] at h
      simpa only [div_mul_eq_mul_div, mul_comm] using h
    have hsum : ‖complexTaylorSum F m z‖ ≤ (m : ℝ) * M := by
      apply (norm_sum_le _ _).trans
      exact (Finset.sum_le_sum fun k _ => hterm k).trans_eq (by simp)
    have hproduct : (R / 2) ^ m * ‖H z‖ ≤ (m + 1 : ℕ) * M := by
      calc
        _ = ‖z ^ m * H z‖ := by rw [norm_mul, norm_pow, hnorm]
        _ = ‖F z - complexTaylorSum F m z‖ := by rw [heq z]; simp
        _ ≤ ‖F z‖ + ‖complexTaylorSum F m z‖ := norm_sub_le _ _
        _ ≤ M + (m : ℝ) * M := add_le_add (hbound z (hsub (Metric.sphere_subset_closedBall hz))) hsum
        _ = _ := by push_cast; ring
    exact (le_div_iff₀ (pow_pos hρ m)).mpr (by simpa only [mul_comm] using hproduct)
  refine ⟨H, hH, heq, fun z hz => ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hH.differentiableOn.diffContOnCl_ball hsub)
  · simpa only [frontier_ball (0 : ℂ) (ne_of_gt hρ)] using hsphere
  · rwa [closure_ball (0 : ℂ) (ne_of_gt hρ)]

#print axioms complexTaylorSum_analytic
#print axioms analytic_taylor_remainder
#print axioms bounded_analytic_taylor_remainder

end Hilbert16.ScalarSubdivision
