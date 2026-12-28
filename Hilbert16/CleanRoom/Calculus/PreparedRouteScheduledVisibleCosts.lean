import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Threshold
/-! # Numerical power comparisons at a visible center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {δ θ : NumericalWidth} {x y : ℕ → ℝ}

theorem Visible.of_magnitude (h : Visible δ x) (le : ∀ᶠ j in atTop, |x j| ≤ |y j|) :
    Visible δ y := by
  obtain ⟨K, hK, bound⟩ := h
  exact ⟨K, hK, (bound.and le).mono fun _ e => e.1.trans e.2⟩

theorem Visible.trans_width (h : Visible δ θ.value) (next : Visible θ x) : Visible δ x := by
  obtain ⟨K, hK, bound⟩ := h
  obtain ⟨L, hL, lower⟩ := next
  refine ⟨K*L, Nat.mul_pos hK hL, ?_⟩
  filter_upwards [bound, lower] with a first second
  rw [abs_of_pos (θ.positive a)] at first
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_pos (δ.positive a) _).le first _).trans second

theorem Visible.shift_ratio (h : Visible δ x) (pos : ∀ a, 0 < x a)
    (limit : Tendsto (fun j => y j / x j) atTop (𝓝 1)) : Visible δ y := by
  obtain ⟨K, hK, bound⟩ := h
  refine ⟨K+1, Nat.succ_pos _, ?_⟩
  filter_upwards [bound, δ.tends_zero.eventually (ge_mem_nhds (half_pos one_pos)),
    limit.eventually (le_mem_nhds (half_lt_self one_pos))] with a first tiny second
  rw [pow_succ, mul_comm]
  rw [abs_of_pos (pos a)] at first
  exact (mul_le_mul tiny first (pow_pos (δ.positive a) _).le (half_pos one_pos).le).trans
    (((le_div_iff₀ (pos a)).mp second).trans (le_abs_self _))

theorem Visible.mul_values (h : Visible δ x) (next : Visible δ y) :
    Visible δ (fun a => x a * y a) := by
  obtain ⟨K, hK, bound⟩ := h
  obtain ⟨L, _, lower⟩ := next
  refine ⟨K+L, by omega, ?_⟩
  filter_upwards [bound, lower] with a first second
  rw [pow_add, abs_mul]
  exact mul_le_mul first second (pow_pos (δ.positive a) _).le (abs_nonneg _)

theorem Visible.positive_power (h : Visible δ x) {p : ℕ} (high : 0 < p) :
    Visible δ (fun a => x a ^ p) := by
  obtain ⟨K, hK, bound⟩ := h
  refine ⟨K*p, Nat.mul_pos hK high, ?_⟩
  filter_upwards [bound] with a first
  rw [pow_mul, abs_pow]
  exact pow_le_pow_left₀ (pow_pos (δ.positive a) _).le first _

/-- A bounded quotient at a power of order at least two makes
the original value smaller than the width.
Source: `05-elimination.tex:790–816,818–834`. -/
theorem scheduled_magnitude_bound (pos : ∀ a, 0 < x a) (small : Tendsto x atTop (𝓝 0))
    {p : ℕ} (high : 1 < p) {c : ℝ} (limit : Tendsto (fun j => y j / x j ^ p) atTop (𝓝 c)) :
    ∀ᶠ a in atTop, |y a| ≤ x a := by
  have lim := limit.abs.mul small
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (ge_mem_nhds one_pos), small.eventually (ge_mem_nhds one_pos)] with a h cap
  have hp := pos a
  have pp := pow_pos hp p
  rw [abs_div, abs_of_pos pp, div_mul_eq_mul_div, div_le_iff₀ pp, one_mul] at h
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact h.trans (pow_le_pow_of_le_one hp.le cap high)

#print axioms Visible.of_magnitude
#print axioms Visible.trans_width
#print axioms Visible.shift_ratio
#print axioms Visible.mul_values
#print axioms Visible.positive_power
#print axioms scheduled_magnitude_bound

end Hilbert16.CleanRoom
