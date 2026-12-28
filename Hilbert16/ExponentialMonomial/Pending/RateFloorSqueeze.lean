import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# Gap-form window squeeze for capped denominators

For fixed cap data, a uniform positive rate floor keeps the angular
window inside `|v| < π/2`, so `cos v` stays above a positive constant
`c₀`; the gap exponential then dominates past an explicit anchor
threshold. Unlike the `C·e^{-u}` squeeze this covers windows whose
constant is anchor-dependent (uncapped/boundary/capped/dependent
ranges), at the price of a uniform rate floor hypothesis.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Real

/-- For fixed cap data, a uniform positive rate floor plus a large
anchor forces the magnitude ratio below one half throughout the
window. Sketch: `c₀ := cos (4/Rmin) > 0` by
`Real.cos_pos_of_mem_Ioo` (4/Rmin < π/2 from `8/π < Rmin`, also
`0 < Rmin`); transfer the window to `|v| ≤ 4/Rmin` by division
monotonicity (`Rmin ≤ R`, both positive); then `c₀ ≤ cos v` by
`Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)`
(4/Rmin ≤ π) with `Real.cos_abs`; so `e^u cos v ≥ c₀e^u`.
For `a - B ≤ u₁ ≤ u₂` with `u₁ ≥ -log c₀` (from `hu.le`,
`hAB`): `c₀ * (e^{u₂} - e^{u₁}) ≥ u₂ - u₁` since
`e^{u₂} - e^{u₁} ≥ e^{u₁} * (u₂ - u₁)` (from
`Real.add_one_le_exp` on the difference) and `c₀ * e^{u₁} ≥ 1`
(`u₁ ≥ -log c₀` by `Real.exp_le_exp` and `Real.exp_log`),
hence `c₀e^u - u ≥ c₀e^{a-B} - (a-B)`; so with `E` the exponent,
`-E = c₀e^u - (u-a) ≥ c₀e^{a-B} + B > log (2x₀/τ)` (by `hA`),
i.e. `E < log (τ/2x₀)`; exponentiate (`Real.exp_lt_exp`,
`Real.exp_log`) and close `(x₀/τ) * exp E < 1/2` by
`mul_lt_mul_left (div_pos hx hτ)` and field simplification. -/
theorem ratio_lt_half_of_rate_floor {x₀ τ a B Rmin u v R : ℝ}
    (hx : 0 < x₀) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hR : 8 / Real.pi < Rmin) (hRle : Rmin ≤ R) (hRpos : 0 < R)
    (hv : |v| ≤ 4 / R) (hu : a - B < u)
    (hAB : -Real.log (Real.cos (4 / Rmin)) ≤ a - B)
    (hA : Real.log (2 * x₀ / τ) - B < Real.cos (4 / Rmin) * Real.exp (a - B)) :
    (x₀ / τ) * Real.exp (u - a - Real.exp u * Real.cos v) < 1 / 2 := by
  let c₀ := Real.cos (4 / Rmin)
  let t := a - B
  have hRmin : 0 < Rmin := by
    have h₈ : 0 < (8 : ℝ) / Real.pi := by positivity
    exact lt_trans h₈ hR
  have hθpos : 0 < 4 / Rmin := by positivity
  have hπR : 8 < Real.pi * Rmin := by
    simpa [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp hR
  have hθ : 4 / Rmin < Real.pi / 2 := by
    apply (div_lt_iff₀ hRmin).2
    nlinarith [hπR]
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθpos], hθ⟩
  have hθπ : 4 / Rmin ≤ Real.pi := by linarith [hθ, Real.pi_pos]
  have hwindow : 4 / R ≤ 4 / Rmin := by
    apply (div_le_div_iff₀ hRpos hRmin).2
    nlinarith [hRle]
  have hcos_abs : c₀ ≤ Real.cos |v| := by
    dsimp [c₀]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v) hθπ (le_trans hv hwindow)
  have hcos : c₀ ≤ Real.cos v := by simpa only [Real.cos_abs] using hcos_abs
  have hexp_t : 1 / c₀ ≤ Real.exp t := by
    have h := (Real.exp_le_exp.mpr hAB)
    rw [Real.exp_neg, Real.exp_log hc₀] at h
    simpa [one_div] using h
  have hc₀t : 1 ≤ c₀ * Real.exp t := by
    calc
      1 = c₀ * (1 / c₀) := by field_simp
      _ ≤ c₀ * Real.exp t := mul_le_mul_of_nonneg_left hexp_t (le_of_lt hc₀)
  have hu_t : t < u := by simpa [t] using hu
  have hdiff : 0 ≤ u - t := le_of_lt (sub_pos.mpr hu_t)
  have hexp_gap : Real.exp t * (u - t + 1) ≤ Real.exp u := by
    calc
      Real.exp t * (u - t + 1) ≤ Real.exp t * Real.exp (u - t) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - t)) (le_of_lt (Real.exp_pos t))
      _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have hgap : c₀ * Real.exp u - (u - a) ≥ c₀ * Real.exp t + B := by
    have hmul := mul_le_mul_of_nonneg_left hexp_gap (le_of_lt hc₀)
    have hmul' : c₀ * (Real.exp t * (u - t + 1)) ≤ c₀ * Real.exp u := by
      simpa [mul_assoc] using hmul
    have hlin : c₀ * Real.exp t + (u - t) ≤ c₀ * Real.exp t * (u - t + 1) := by
      have h := mul_le_mul_of_nonneg_right hc₀t hdiff
      nlinarith [h]
    have hbase : c₀ * Real.exp t + (u - t) ≤ c₀ * Real.exp u := by
      calc
        c₀ * Real.exp t + (u - t) ≤ c₀ * Real.exp t * (u - t + 1) := hlin
        _ = c₀ * (Real.exp t * (u - t + 1)) := by ring
        _ ≤ c₀ * Real.exp u := hmul'
    dsimp [t] at *
    nlinarith [hbase]
  have hgap_strict : Real.log (2 * x₀ / τ) < c₀ * Real.exp u - (u - a) := by
    have hA' : Real.log (2 * x₀ / τ) < c₀ * Real.exp t + B := by
      dsimp [t] at hA ⊢
      linarith
    exact lt_of_lt_of_le hA' hgap
  have hmulcos : c₀ * Real.exp u ≤ Real.exp u * Real.cos v := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hcos (le_of_lt (Real.exp_pos u))
  have hE : u - a - Real.exp u * Real.cos v < -Real.log (2 * x₀ / τ) := by
    nlinarith [hgap_strict, hmulcos]
  have hq : 0 < 2 * x₀ / τ := by positivity
  have hexp : Real.exp (u - a - Real.exp u * Real.cos v) < τ / (2 * x₀) := by
    have h := Real.exp_lt_exp.mpr hE
    rw [Real.exp_neg, Real.exp_log hq] at h
    convert h using 1 <;> field_simp
  have hfinal := mul_lt_mul_of_pos_left hexp (div_pos hx hτ)
  have hcancel : x₀ / τ * (τ / (2 * x₀)) = (1 : ℝ) / 2 := by field_simp
  rw [hcancel] at hfinal
  exact hfinal

end Hilbert16.ExponentialMonomial
