import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.LocalInverse
/-! # Power-sized image balls on an independent product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric ContinuousLinearMap Hilbert16.EliminationNumerics
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An inverse at the selected input with prescribed source and
image powers. The same inverse gives displacement and derivative
bounds throughout the image ball.
Source: `05-elimination.tex:184–229,566–590,649–673`. -/
structure ScheduledLocalInverse (f : V → V) (w : ℝ) (N order extra : ℕ)
    (K : ℝ) (B : ℕ → ℝ) where
  back : V → V
  smooth : ContDiffOn ℝ order back (ball (f 0) (w ^ ((N+1+extra)+N+1)))
  maps : MapsTo back (ball (f 0) (w ^ ((N+1+extra)+N+1))) (ball 0 (w ^ (N+1+extra)))
  right : ∀ y ∈ ball (f 0) (w ^ ((N+1+extra)+N+1)), f (back y) = y
  left : ∀ x ∈ ball (0 : V) (w ^ (N+1+extra)), f x ∈ ball (f 0) (w ^ ((N+1+extra)+N+1)) →
    back (f x) = x
  unique : InjOn f (ball 0 (w ^ (N+1+extra)))
  correction : ∀ y ∈ ball (f 0) (w ^ ((N+1+extra)+N+1)),
    ‖back y‖ ≤ 2*K * (w^N)⁻¹ * ‖y - f 0‖
  derivative : ∀ y ∈ ball (f 0) (w ^ ((N+1+extra)+N+1)), fderiv ℝ back y = (fderiv ℝ f (back y)).inverse
  jets : ∀ j, 1 ≤ j → j ≤ order → ∀ y ∈ ball (f 0) (w ^ ((N+1+extra)+N+1)),
    ‖iteratedFDeriv ℝ j back y‖ ≤ B j * (w ^ (N * (j*j)))⁻¹

variable [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Extra source powers can be required by a previous stage.
The inverse derivative powers depend only on the sampled inverse
power, since the finite forward jets are uniformly bounded on the
independent room.
Source: `05-elimination.tex:184–229,566–590`. -/
theorem scheduled_product_inverse {N order extra : ℕ} (request : 2 ≤ order)
    {w : ℕ → ℝ} (pos : ∀ᶠ a in atTop, 0 < w a) (small : Tendsto w atTop (𝓝 0))
    (f : ℕ → V → V) {K L : ℝ} (hk : 1 ≤ K) (hl : 1 ≤ L)
    (room : ∀ᶠ a in atTop,
      ContDiffOn ℝ order (f a) (ball 0 (w a ^ (N+1+extra))) ∧
      ∀ j, 1 ≤ j → j ≤ order → ∀ x ∈ ball 0 (w a ^ (N+1+extra)), ‖iteratedFDeriv ℝ j (f a) x‖ ≤ L)
    (inv : ∀ᶠ a in atTop, (fderiv ℝ (f a) 0).IsInvertible ∧
      ‖(fderiv ℝ (f a) 0).inverse‖ ≤ K * (w a ^ N)⁻¹) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧ ∀ᶠ a in atTop,
      Nonempty (ScheduledLocalInverse (f a) (w a) N order extra K B) := by
  obtain ⟨C, hC, bounds⟩ := inverse_derivative_bounds (E := V) order
  have hK := zero_lt_one.trans_le hk
  have hL := zero_lt_one.trans_le hl
  let B (j : ℕ) := inverseKappa C j ^ j * (K * L) ^ (j*j)
  have cost := small.const_mul (K*L)
  have spare := small.const_mul (4*K)
  rw [mul_zero] at cost spare
  refine ⟨B, fun j => mul_pos (pow_pos (zero_lt_one.trans_le (one_le_inverseKappa hC j)) _)
    (pow_pos (mul_pos hK hL) _), ?_⟩
  filter_upwards [room, inv, pos, small.eventually (ge_mem_nhds one_pos),
    cost.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    spare.eventually (ge_mem_nhds one_pos)] with a data inverse hp unit tiny fit
  let r := w a
  change 0 < r at hp
  let l := K * (r^N)⁻¹
  have large : 1 ≤ l := one_le_mul_of_one_le_of_one_le hk
    ((one_le_inv₀ (pow_pos hp _)).mpr (pow_le_one₀ hp.le unit))
  have lp : 0 < l := zero_lt_one.trans_le large
  obtain ⟨A, eq⟩ := inverse.1
  have bound : ‖A.symm.toContinuousLinearMap‖ ≤ l := by
    have result := inverse.2
    rw [← eq, inverse_equiv] at result
    exact result
  have pay : r ^ (N+1+extra) * l * L ≤ 1/2 := by
    refine le_trans ?_ tiny
    calc
      _ = K * L * r ^ (1+extra) := by
        rw [add_assoc N 1 extra, pow_add]
        unfold l
        field_simp
      _ ≤ K * L * w a :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le unit (by omega)) (mul_pos hK hL).le
  have subset : ball (f a 0) (r^((N+1+extra)+N+1)) ⊆ ball (f a 0) (r^(N+1+extra)/(4*l)) := by
    apply ball_subset_ball
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = r^(N+1+extra) * (4*K*r) := by
        unfold l
        rw [pow_succ, pow_add r (N+1+extra) N]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (pow_pos hp _).le fit
  obtain ⟨g, smooth, maps, right, left, inj, correction, diff, _⟩ := local_inverse_of_bounds
    request (pow_pos hp _) large bound le_rfl data.1 eq.symm data.2 pay
  have near := (near_identity_of_bounds request lp.le bound data.1 eq.symm data.2 pay).2
  have jets := inverse_iteratedFDeriv_bound (by omega : 1 ≤ order) hC bounds isOpen_ball
    isOpen_ball data.1 smooth (fun x hx => maps x hx) A large hl bound data.2 near diff
  refine ⟨⟨g, smooth.mono subset, fun _ h => maps _ (subset h), fun _ h => right _ (subset h),
    fun _ h hy => left _ h (subset hy), inj, ?_, fun _ h => diff _ (subset h), ?_⟩⟩
  · intro y hy
    have h := correction y (subset hy)
    rw [sub_zero] at h
    rw [mul_assoc 2 K]
    exact h
  · intro j hj h y hy
    refine (jets j h j hj le_rfl y (subset hy)).trans_eq ?_
    change (inverseKappa C j * (l*L)^j)^j = B j * (r^(N*(j*j)))⁻¹
    rw [pow_mul r, ← inv_pow, mul_pow, ← pow_mul]
    unfold B l
    rw [mul_right_comm K, mul_pow]
    ring

#print axioms scheduled_product_inverse

end Hilbert16.CleanRoom.Route
