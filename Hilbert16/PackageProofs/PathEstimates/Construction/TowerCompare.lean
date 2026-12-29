import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
/-!
# Elementary comparisons of iterated exponentials

Polynomials are eventually dominated by the exponential, and the levels
`exp^[n] (2 f)` are dominated, with any fixed polynomial loss, by the
exponential of `exp^[n] (f / 2)`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Set Filter
open scoped Topology

theorem exp_iter_ge (x : ℝ) (n : ℕ) : x ≤ (Real.exp^[n]) x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Real.add_one_le_exp _).trans' (by linarith))

theorem eventually_poly_le_exp (C : ℝ) (P : ℕ) : ∀ᶠ y in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y ≤
        1 * Real.exp y := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
        Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) by
      field_simp] at this
    linarith
  have h4 : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have h5 : |C| * (1 + y) ^ P = (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]; simp
  have h6 : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Eventually `C x plog P x ≤ x²`. -/
theorem eventually_mul_plog_le_sq (C : ℝ) (P : ℕ) :
    ∀ᶠ x in atTop, C * x * plog P x ≤ x ^ 2 := by
  have h := Real.tendsto_log_atTop.eventually (eventually_poly_le_exp C P)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  simp only [Function.comp_apply, Real.exp_log hx0] at hx
  unfold plog
  nlinarith

end Hilbert16.PackageProofs.PathEstimates
