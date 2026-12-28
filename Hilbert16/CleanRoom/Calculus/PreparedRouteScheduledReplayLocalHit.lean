import Hilbert16.EliminationNumerics.LocalInverse
import Hilbert16.EliminationNumerics.ReplayMap
/-! # Exact correction with bounded forward derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric ContinuousLinearMap Hilbert16.EliminationNumerics
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- At each index take a radius one power smaller than the
reciprocal inverse bound. The available image and correction powers
are chosen independently of all derivative and discrepancy constants.
Source: `05-elimination.tex:184–229,383–400`. -/
theorem scheduled_local_hit {w : ℕ → ℝ} (pos : ∀ a, 0 < w a)
    (small : Tendsto w atTop (𝓝 0)) {N t : ℕ}
    (f : ℕ → V → V) (y : ℕ → V)
    {K L C : ℝ} (hK : 1 ≤ K) (hL : 0 < L) (_hC : 0 ≤ C)
    (room : ∀ᶠ a in atTop,
      ContDiffOn ℝ (2 : ℕ) (f a) (ball 0 (w a ^ (N+1))) ∧
      ∀ j, 1 ≤ j → j ≤ 2 → ∀ x ∈ ball 0 (w a ^ (N+1)), ‖iteratedFDeriv ℝ j (f a) x‖ ≤ L)
    (inv : ∀ᶠ a in atTop, (fderiv ℝ (f a) 0).IsInvertible ∧
      ‖(fderiv ℝ (f a) 0).inverse‖ ≤ K * (w a ^ N)⁻¹)
    (error : ∀ᶠ a in atTop, ‖y a - f a 0‖ ≤ C * w a ^ (N + (N+1) + (t+1))) :
    ∀ᶠ a in atTop, ∃ z ∈ ball (0 : V) (w a ^ (N+1)), f a z = y a ∧
      ‖z‖ ≤ 2 * K * C * w a ^ ((N+1) + (t+1)) ∧
      (fderiv ℝ (f a) z).IsInvertible ∧ ‖(fderiv ℝ (f a) z).inverse‖ ≤ 2*K * (w a ^ N)⁻¹ := by
  have curvature := small.const_mul (K * L)
  rw [mul_zero] at curvature
  have fit := (small.pow (t+1)).const_mul (4*K*C)
  rw [zero_pow (Nat.succ_ne_zero _), mul_zero] at fit
  filter_upwards [room, inv, error, small.eventually (ge_mem_nhds one_pos),
    curvature.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    fit.eventually (gt_mem_nhds one_pos)] with a data inverse gap unit cost close
  let r := w a
  let l := K * (r^N)⁻¹
  have hp : 0 < r := pos a
  have kp := zero_lt_one.trans_le hK
  have hl : 1 ≤ l := one_le_mul_of_one_le_of_one_le hK
    ((one_le_inv₀ (pow_pos hp _)).mpr (pow_le_one₀ hp.le unit))
  have lp : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨A, eq⟩ := inverse.1
  have bound : ‖A.symm.toContinuousLinearMap‖ ≤ l := by
    have result := inverse.2
    rw [← eq, inverse_equiv] at result
    exact result
  have product : r ^ (N+1) * l * L ≤ 1/2 := by
    refine le_trans (le_of_eq ?_) cost
    change r ^ (N+1) * (K * (r^N)⁻¹) * L = K * L * r
    rw [pow_succ]
    field_simp
  obtain ⟨g, _, maps, right, _, _, correct, _⟩ := local_inverse_of_bounds (K := 2)
    (x₀ := 0) (f := f a) (L := A) le_rfl (pow_pos hp (N+1)) hl bound le_rfl data.1 eq.symm data.2 product
  have inside : y a ∈ ball (f a 0) (r^(N+1)/(4*l)) := by
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right gap (by positivity : 0 ≤ 4*l)).trans_lt ?_
    calc
      _ = r^(N+1) * (4*K*C * r^(t+1)) := by
        change C * r^(N+(N+1)+(t+1)) * (4*(K*(r^N)⁻¹)) = _
        rw [pow_add, pow_add]
        field_simp
      _ < _ := (mul_lt_mul_of_pos_left close (pow_pos hp (N+1))).trans_eq (mul_one _)
  have near := (near_identity_of_bounds (K := 2) le_rfl lp.le bound data.1 eq.symm data.2 product).1
  obtain ⟨B, read, inv⟩ := exists_equiv_of_near A _ bound (near _ (maps _ inside))
    (by rw [mul_comm L, ← mul_assoc, mul_comm l]; exact product)
  refine ⟨g (y a), maps _ inside, right _ inside, ?_, ⟨B, read⟩, ?_⟩
  swap
  ·
    rw [← read, inverse_equiv, mul_assoc]
    exact inv
  have displacement := correct _ inside
  rw [sub_zero] at displacement
  refine displacement.trans ((mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ 2*l)).trans_eq ?_)
  change 2 * (K * (r^N)⁻¹) * (C * r^(N+(N+1)+(t+1))) = 2*K*C*r^((N+1)+(t+1))
  rw [pow_add, pow_add, pow_add r (N+1) (t+1)]
  field_simp

#print axioms scheduled_local_hit

end Hilbert16.CleanRoom.Route
