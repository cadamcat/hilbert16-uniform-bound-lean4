import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # Negligible values below every power of a comparable width

A value smaller than every power of a floor is smaller than every power of
a width whose logarithm is comparable with the logarithm of the floor.
Source: `05-elimination.tex:870–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter

/-- A value negligible against a floor lies below every power of a unit
width whose logarithm is comparable with that of the floor. -/
theorem ComparableLogs.le_pow_of_negligible {ρ δ x : ℕ → ℝ} (comp : ComparableLogs ρ δ)
    (neg : ∀ N : ℕ, ∀ᶠ a in atTop, |x a| ≤ δ a ^ N)
    (hρ : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (hδ : ∀ᶠ a in atTop, 0 < δ a ∧ δ a ≤ 1) (pw : ℕ) :
    ∀ᶠ a in atTop, |x a| ≤ ρ a ^ pw := by
  obtain ⟨c,K,_,hK,ev⟩ := comp
  obtain ⟨N,hN⟩ := exists_nat_ge (K * pw)
  filter_upwards [ev,neg N,hρ,hδ] with a ha hx hr hd
  refine hx.trans ?_
  have lr : Real.log (ρ a) ≤ 0 := Real.log_nonpos hr.1.le hr.2
  have ld : Real.log (δ a) ≤ 0 := Real.log_nonpos hd.1.le hd.2
  rw [abs_of_nonpos lr,abs_of_nonpos ld] at ha
  have h1 : (pw:ℝ) * -Real.log (ρ a) ≤ (pw:ℝ) * (K * -Real.log (δ a)) :=
    mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg pw)
  have h2 : (N:ℝ) * Real.log (δ a) ≤ (K * pw) * Real.log (δ a) := mul_le_mul_of_nonpos_right hN ld
  have key : (N:ℝ) * Real.log (δ a) ≤ (pw:ℝ) * Real.log (ρ a) := by nlinarith [h1,h2]
  rw [← Real.log_le_log_iff (pow_pos hd.1 N) (pow_pos hr.1 pw),Real.log_pow,Real.log_pow]
  exact key

#print axioms ComparableLogs.le_pow_of_negligible

end Hilbert16.CleanRoom
