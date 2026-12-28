import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Factors
/-! # Moderate factors at a smaller scale

A factor moderate in a scale is moderate in every smaller scale tending to zero
above which a power of it lies: the power of the larger scale is bounded below
by a power of the smaller one.
Source: `05-elimination.tex:403–435,593–605,798–805`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A factor moderate in one scale is moderate in a smaller scale tending to
zero above a positive multiple of whose power the first scale lies. -/
theorem moderate.of_scale {m : ℕ} {γ : Space m} {scale : ℕ → Space m} {ρ η : ℕ → ℝ}
    (h : moderate γ scale ρ) {c : ℝ} (hc : 0 < c) {s : ℕ}
    (le : ∀ᶠ a in atTop, 0 < η a ∧ c * η a ^ s ≤ ρ a) (lim : Tendsto η atTop (𝓝 0))
    (unit : ∀ᶠ a in atTop, ρ a ≤ 1) :
    moderate γ scale η := by
  obtain ⟨N, ev⟩ := h
  refine ⟨s * N + 1, ?_⟩
  have smallη : ∀ᶠ a in atTop, η a ≤ c ^ N := lim.eventually (ge_mem_nhds (pow_pos hc N))
  filter_upwards [ev, le, smallη, unit] with a ha hl hs hu
  have hη := hl.1
  have below : η a ^ (s * N + 1) ≤ ρ a ^ N := by
    calc η a ^ (s * N + 1) = η a * (η a ^ s) ^ N := by rw [pow_succ, pow_mul, mul_comm]
      _ ≤ c ^ N * (η a ^ s) ^ N := mul_le_mul_of_nonneg_right hs (pow_nonneg (pow_nonneg hη.le _) _)
      _ = (c * η a ^ s) ^ N := by rw [mul_pow]
      _ ≤ ρ a ^ N := pow_le_pow_left₀ (mul_nonneg hc.le (pow_nonneg hη.le _)) hl.2 N
  exact ⟨below.trans ha.1, below.trans ha.2⟩

#print axioms moderate.of_scale

end Hilbert16.CleanRoom.Factors
