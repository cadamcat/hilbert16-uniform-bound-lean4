import Hilbert16.ScalarSubdivision.AnalyticTaylorRemainders
import Hilbert16.ScalarSubdivision.CauchyJetBounds
/-! # Small analytic remainders after inner state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

def scaledTaylorRemainder (H : ℂ → ℂ) (m : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  (s : ℂ) * z ^ m * H ((s : ℂ) * z)

theorem scaledTaylorRemainder_room {R T s : ℝ} (hs : 0 ≤ s)
    (hroom : s * (2 * T) ≤ R / 2) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (2 * T)) :
    (s : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (R / 2) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left hz.le hs).trans hroom

theorem scaledTaylorRemainder_analytic {H : ℂ → ℂ} {R T s : ℝ} (m : ℕ)
    (hR : 0 < R) (hs : 0 ≤ s) (hroom : s * (2 * T) ≤ R / 2)
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) :
    AnalyticOnNhd ℂ (scaledTaylorRemainder H m s) (Metric.ball 0 (2 * T)) := by
  intro z hz
  have hz' := scaledTaylorRemainder_room hs hroom hz
  have hmem : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) R :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz').trans_lt (by linarith))
  exact (analyticAt_const.mul (analyticAt_id.pow m)).mul
    ((hH _ hmem).comp (analyticAt_const.mul analyticAt_id))

/-- The full normalized error is O(s) on a specified larger disk.
Source: 09-subdivision.tex:487–493. -/
theorem scaledTaylorRemainder_bound {H : ℂ → ℂ} {R T s K : ℝ} (m : ℕ)
    (hs : 0 ≤ s) (hK : 0 ≤ K) (hroom : s * (2 * T) ≤ R / 2)
    (hbound : ∀ r ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖H r‖ ≤ K)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (2 * T)) :
    ‖scaledTaylorRemainder H m s z‖ ≤ ((2 * T) ^ m * K) * s := by
  have hz' : ‖z‖ ≤ 2 * T := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le
  simp only [scaledTaylorRemainder, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs, norm_pow]
  calc
    _ ≤ (s * (2 * T) ^ m) * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz' m) hs)
        (hbound _ (scaledTaylorRemainder_room hs hroom hz)) (norm_nonneg _)
        (mul_nonneg hs (pow_nonneg ((norm_nonneg z).trans hz') m))
    _ = _ := by ring

def scaledRemainderJetConstant (m N : ℕ) (T K : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), j.factorial * ((2 * T) ^ m * K) / (T / 4) ^ j

theorem scaledRemainderJetConstant_positive (m N : ℕ) {T K : ℝ}
    (hT : 0 < T) (hK : 0 < K) : 0 < scaledRemainderJetConstant m N T K := by
  unfold scaledRemainderJetConstant
  apply Finset.sum_pos
  · intro j _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩

/-- Every fixed finite jet budget is also O(s), on a smaller disk with
fixed Cauchy room. Source: 09-subdivision.tex:487–505. -/
theorem scaledTaylorRemainder_jet_sum_bound {H : ℂ → ℂ} {R T s K : ℝ} (m N : ℕ)
    (hR : 0 < R) (hT : 0 < T) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hroom : s * (2 * T) ≤ R / 2)
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R))
    (hbound : ∀ r ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖H r‖ ≤ K)
    {z : ℂ} (hz : ‖z‖ ≤ 3 * T / 2) :
    ∑ j ∈ Finset.range (N + 1), ‖iteratedDeriv j (scaledTaylorRemainder H m s) z‖ ≤
      scaledRemainderJetConstant m N T K * s := by
  unfold scaledRemainderJetConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h := cauchy_inner_jet_bound hT
    (scaledTaylorRemainder_analytic m hR hs hroom hH)
    (fun w hw => scaledTaylorRemainder_bound m hs hK hroom hbound hw) hz j
  convert h using 1 <;> ring

#print axioms scaledTaylorRemainder_analytic
#print axioms scaledTaylorRemainder_bound
#print axioms scaledRemainderJetConstant_positive
#print axioms scaledTaylorRemainder_jet_sum_bound

end Hilbert16.ScalarSubdivision
