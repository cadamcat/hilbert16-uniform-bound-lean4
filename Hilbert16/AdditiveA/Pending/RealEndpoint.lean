import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.PrimitiveModels
/-! # The real outer endpoint solves the complex action equation nearby -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

/- Proof sketch. Put `r = W / q > 1`. `Q - W = δ q log r`, so `|W - Q| ≤ |δ| q log r ≤
|δ| q (r - 1) ≤ |δ| W` (`Real.log_le_sub_one_of_pos`); hence `W ≤ Q / (1 - |δ|)` and
`|W - Q| ≤ |δ| Q / (1 - |δ|) ≤ Q / 4` (`Q = W + δ q log r > 0` follows from
`W ≥ |δ| W`). Complex form: `Complex.log ((W : ℂ) / q) = (Real.log (W / q) : ℂ)`
(`Complex.ofReal_div`, `Complex.ofReal_log` with `0 ≤ W / q`), and `action q δ W = Q`
unfolds to `W + δ * q * Real.log (W / q) = Q`; cast with `push_cast`. -/
/-- A real outer endpoint with `action q δ W = Q` is a solution of the complex
action equation within a quarter of `Q`. Source: `06-additive.tex:35–61`. -/
theorem real_endpoint_near {q Q δ W : ℝ} (hq : 0 < q) (hW : q < W) (hδ : |δ| < 1 / 64)
    (hact : action q δ W = Q) :
    ‖(W : ℂ) - Q‖ ≤ ‖(Q : ℂ)‖ / 4 ∧
      (W : ℂ) + (δ : ℂ) * q * Complex.log ((W : ℂ) / q) = Q := by
  have hW_pos : 0 < W := hq.trans hW
  have hr_pos : 0 < W / q := div_pos hW_pos hq
  have hr_one : 1 < W / q := (one_lt_div hq).mpr hW
  have hlog_pos : 0 < Real.log (W / q) := Real.log_pos hr_one
  have hact' : W + δ * q * Real.log (W / q) = Q := hact
  have h_eq : (W : ℂ) + (δ : ℂ) * q * Complex.log ((W : ℂ) / q) = Q := by
    have hr_nonneg : 0 ≤ W / q := hr_pos.le
    rw [← Complex.ofReal_div, ← Complex.ofReal_log hr_nonneg]
    exact_mod_cast hact'
  refine ⟨?_, h_eq⟩
  have hlog_le : Real.log (W / q) ≤ W / q - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hq_mul_le : q * Real.log (W / q) ≤ W := by
    have h1 : q * Real.log (W / q) ≤ q * (W / q - 1) :=
      mul_le_mul_of_nonneg_left hlog_le hq.le
    have h2 : q * (W / q - 1) = W - q := by
      rw [mul_sub, mul_div_cancel₀ W hq.ne', mul_one]
    linarith
  have h_diff : |W - Q| ≤ (1 / 64 : ℝ) * W := by
    have hsub : Q - W = δ * (q * Real.log (W / q)) := by
      linarith [hact']
    have habs : |Q - W| = |δ| * (q * Real.log (W / q)) := by
      rw [hsub, abs_mul, abs_of_pos (mul_pos hq hlog_pos)]
    rw [abs_sub_comm] at habs
    have h3 : |δ| * (q * Real.log (W / q)) ≤ |δ| * W :=
      mul_le_mul_of_nonneg_left hq_mul_le (abs_nonneg δ)
    have h4 : |δ| * W ≤ (1 / 64 : ℝ) * W := by
      nlinarith [hδ.le, hW_pos.le]
    linarith
  have hW_sub : W - Q ≤ (1 / 64 : ℝ) * W := by
    have : W - Q ≤ |W - Q| := le_abs_self (W - Q)
    linarith
  have hQ_pos : 0 < Q := by linarith
  have h_bound : |W - Q| ≤ Q / 4 := by linarith
  have h_norm_diff : ‖(W : ℂ) - Q‖ = |W - Q| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h_norm_Q : ‖(Q : ℂ)‖ = Q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ_pos]
  rw [h_norm_diff, h_norm_Q]
  exact h_bound

end Hilbert16.AdditiveA
