import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
/-! # The surviving coefficients of the prepared even center sum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter
open scoped Topology

/-- On the selected lower chart a nonzero normalized even sum forces
a nonzero limiting Taylor coefficient. Each term is divided by the
common scale using its own exact integer power.
Source: `05-elimination.tex:737–759,773–790`. -/
theorem prepared_center_surviving_coefficient
    (p l : ℕ) (hl : 0 < l) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (s H : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (identity : ∀ᶠ a in atTop, H a = ∑ j ∈ Finset.range (p - 1), c j a ^ (2 * (l / (p - j))))
    (limits : ∀ j < p - 1, Tendsto (fun a => c j a / s a ^ (p - j)) atTop (𝓝 (γ j)))
    {U : ℝ} (unit : Tendsto (fun a => H a / s a ^ (2*l)) atTop (𝓝 U)) (nonzero : U ≠ 0) :
    ∃ j < p - 1, γ j ≠ 0 := by
  let e (j : ℕ) := 2 * (l / (p - j))
  have powers (j : ℕ) (hj : j < p - 1) : (p - j) * e j = 2*l := by
    have d := multiple (p - j) (by omega) (by omega)
    change (p - j) * (2 * (l / (p - j))) = 2*l
    rw [Nat.mul_left_comm]
    rw [Nat.mul_div_cancel' d]
  have read : (fun a => H a / s a ^ (2*l)) =ᶠ[atTop]
      (fun a => ∑ j ∈ Finset.range (p - 1), (c j a / s a ^ (p - j)) ^ e j) := by
    filter_upwards [identity] with a eq
    rw [eq, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j inRange
    rw [div_pow, ← pow_mul, powers j (Finset.mem_range.mp inRange)]
  have sumLimit := tendsto_finsetSum (Finset.range (p - 1))
    (fun j hj => (limits j (Finset.mem_range.mp hj)).pow (e j))
  have output : U = ∑ j ∈ Finset.range (p - 1), (γ j) ^ e j :=
    tendsto_nhds_unique (unit.congr' read) sumLimit
  by_contra! absent
  apply nonzero
  rw [output]
  apply Finset.sum_eq_zero
  intro j hj
  rw [absent j (Finset.mem_range.mp hj), zero_pow]
  intro zero
  have ep := powers j (Finset.mem_range.mp hj)
  rw [zero, Nat.mul_zero] at ep
  omega

#print axioms prepared_center_surviving_coefficient

end Hilbert16.CleanRoom.Route
