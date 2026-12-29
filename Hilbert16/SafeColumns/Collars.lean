import Hilbert16.SafeColumns.Columns
import Hilbert16.SafeColumns.CollarWindow
/-!
# Safe columns on exceptional collar windows

Uniform common columns keep their detuning on every active exceptional
collar window. At an active column `D_p > Z_j / f_j^{K+3}` forces
`f_j = O(log D_p)`, so the owning sweep speed is polynomial in `D_p`, while
the window has width `O(e^{-D_p} log(2 + D_p))`.
Source: 02-flags.tex:842–917.
-/

noncomputable section

namespace Hilbert16.SafeColumns

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- An active exceptional constant controls the owning logarithm. -/
theorem exceptional_controls_owner {f D K F₀ : ℝ} (hf1 : 1 ≤ f) (hF₀ : F₀ ≤ f)
    (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) (hK : K + 3 ≤ 7)
    (hD : Real.exp f / Real.rpow f (K + 3) < D) :
    Real.exp (f / 2) < D ∧ Real.exp f ≤ D ^ 2 ∧ f ≤ 2 * D := by
  have hrpos : 0 < Real.rpow f (K + 3) := Real.rpow_pos_of_pos (by linarith) _
  have hr7 : Real.rpow f (K + 3) ≤ f ^ 7 := by
    have := Real.rpow_le_rpow_of_exponent_le hf1 hK
    simpa [Real.rpow_natCast] using this
  have hDpos : 0 < D := lt_of_le_of_lt (div_nonneg (Real.exp_pos f).le hrpos.le) hD
  have h1 : Real.exp f < D * Real.exp (f / 2) := by
    rw [div_lt_iff₀ hrpos] at hD
    calc Real.exp f < D * Real.rpow f (K + 3) := hD
      _ ≤ D * f ^ 7 := mul_le_mul_of_nonneg_left hr7 hDpos.le
      _ ≤ D * Real.exp (f / 2) := mul_le_mul_of_nonneg_left (hF₀7 f hF₀) hDpos.le
  have hsplit : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (f / 2) < D := by
    rw [hsplit] at h1
    exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le
  refine ⟨h2, ?_, ?_⟩
  · rw [hsplit, sq]
    exact mul_le_mul h2.le h2.le (Real.exp_pos _).le hDpos.le
  · have h3 : f / 2 < Real.log D := by
      rw [Real.lt_log_iff_exp_lt hDpos]; exact h2
    have h4 := Real.log_le_sub_one_of_pos hDpos
    linarith

/-- Polynomial times `e^{-D}` becomes arbitrarily small. -/
theorem eventually_const_mul_pow_mul_exp_neg_le (K ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ D in atTop, K * (D ^ n * Real.exp (-D)) ≤ ε := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

end Hilbert16.SafeColumns

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.SafeColumns

end Hilbert16.Blueprint.Packages
