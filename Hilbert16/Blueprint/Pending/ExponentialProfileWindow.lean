import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.Systems
/-! # The window of an exponential return profile -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/- Sketch. source: 03-separation.tex:1146–1166 (the exponential return converges to the probed
value on every fixed window about the anchors as `δ_q → 0`); idea: as `probe_slow_window`
(Separation/Pending/ProbeSlowWindow.lean, proof after its sketch): with `|z.re − anchor q| ≤ r`
and `|z.im| ≤ r`, `‖z − anchor q‖ ≤ 2 r =: M`; by `hvalue` each coordinate of
`value q z − t` is `(t j − b j) (e^{−δ_q (z − anchor q)} − 1)`, of norm at most
`‖t − b‖ (Real.exp (|δ_q| M) − 1)` (`Complex.norm_exp_sub_one_le` for small argument, or the
power series bound); `δ_q → 0` and continuity of `Real.exp` at `0` make this `< ε`
eventually; the sup norm of `Fin n → ℂ` is bounded coordinatewise (`pi_norm_lt_iff`);
constants: `M = 2 r`. -/
/-- An exponential return `b + (t − b) e^{−δ_q (z − c_q)}` with vanishing rates approaches `t`
uniformly on every fixed window about the centres `c_q`.
Source: `03-separation.tex:1146–1166`. -/
theorem exponentialProfile_window {n : ℕ} (b t : Space n) (anchor delta : ℕ → ℝ)
    (value : ℕ → ℂ → ComplexSpace n) (hdelta : Tendsto delta atTop (𝓝 0))
    (hvalue : ∀ q z j, value q z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) * Complex.exp (-(delta q : ℂ) * (z - (anchor q : ℂ)))) :
    ∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop, ∀ z : ℂ,
      |z.re - anchor q| ≤ r → |z.im| ≤ r → ‖value q z - (fun j => (t j : ℂ))‖ < ε := by
  intro r ε hr hε
  let M : ℝ := 2 * r
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let boundC : ℝ := 2 * (‖t - b‖ + 1) * M
  have hC_pos : 0 < boundC := by
    dsimp [boundC]
    positivity
  have hdelta_abs : Tendsto (fun q => |delta q|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hdelta.abs
  have hC_tendsto : Tendsto (fun q => boundC * |delta q|) atTop (𝓝 0) := by
    have h := hdelta_abs.const_mul boundC
    simpa only [mul_zero] using h
  have hmin_pos : (0 : ℝ) < min 1 ε := lt_min zero_lt_one hε
  have hevt : ∀ᶠ q in atTop, boundC * |delta q| < min 1 ε :=
    hC_tendsto.eventually (eventually_lt_nhds hmin_pos)
  filter_upwards [hevt] with q hq z hre him
  have hq_one : boundC * |delta q| < 1 := lt_of_lt_of_le hq (min_le_left 1 ε)
  have hq_eps : boundC * |delta q| < ε := lt_of_lt_of_le hq (min_le_right 1 ε)
  have hznorm : ‖z - (anchor q : ℂ)‖ ≤ M := by
    calc ‖z - (anchor q : ℂ)‖
      _ ≤ |(z - (anchor q : ℂ)).re| + |(z - (anchor q : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - anchor q| + |z.im| := by
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
          sub_zero]
      _ ≤ r + r := add_le_add hre him
      _ = M := by dsimp [M]; ring
  let w : ℂ := -(delta q : ℂ) * (z - (anchor q : ℂ))
  have hwnorm : ‖w‖ ≤ |delta q| * M := by
    calc ‖w‖ = ‖-(delta q : ℂ)‖ * ‖z - (anchor q : ℂ)‖ := norm_mul _ _
      _ = ‖(delta q : ℂ)‖ * ‖z - (anchor q : ℂ)‖ := by rw [norm_neg]
      _ = |delta q| * ‖z - (anchor q : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |delta q| * M := mul_le_mul_of_nonneg_left hznorm (abs_nonneg _)
  have hqM : |delta q| * M ≤ boundC * |delta q| := by
    dsimp [boundC]
    calc |delta q| * M ≤ |delta q| * (2 * (‖t - b‖ + 1) * M) :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; nlinarith [norm_nonneg (t - b)])
          (abs_nonneg _)
      _ = (2 * (‖t - b‖ + 1) * M) * |delta q| := mul_comm _ _
  have hw_le_one : ‖w‖ ≤ 1 := by
    calc ‖w‖ ≤ |delta q| * M := hwnorm
      _ ≤ boundC * |delta q| := hqM
      _ ≤ 1 := le_of_lt hq_one
  have hexp : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw_le_one
  have hexp_bound : ‖Complex.exp w - 1‖ ≤ 2 * (|delta q| * M) :=
    hexp.trans (mul_le_mul_of_nonneg_left hwnorm (by norm_num))
  have hcoord_le : ∀ j : Fin n,
      ‖(value q z - (fun j => (t j : ℂ))) j‖ ≤ boundC * |delta q| := by
    intro j
    have hval : (value q z - (fun j => (t j : ℂ))) j =
        ((t j - b j : ℝ) : ℂ) * (Complex.exp (-(delta q : ℂ) *
          (z - (anchor q : ℂ))) - 1) := by
      change value q z j - (t j : ℂ) = _
      rw [hvalue]
      push_cast
      ring
    have hval_w : (value q z - (fun j => (t j : ℂ))) j =
        ((t j - b j : ℝ) : ℂ) * (Complex.exp w - 1) := by
      simpa only [w] using hval
    calc ‖(value q z - (fun j => (t j : ℂ))) j‖
      _ = ‖((t j - b j : ℝ) : ℂ) * (Complex.exp w - 1)‖ := by rw [hval_w]
      _ = ‖((t j - b j : ℝ) : ℂ)‖ * ‖Complex.exp w - 1‖ := norm_mul _ _
      _ = |t j - b j| * ‖Complex.exp w - 1‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖t - b‖ * ‖Complex.exp w - 1‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa [Pi.sub_apply] using norm_le_pi_norm (t - b) j) (norm_nonneg _)
      _ ≤ ‖t - b‖ * (2 * (|delta q| * M)) :=
          mul_le_mul_of_nonneg_left hexp_bound (norm_nonneg _)
      _ = (2 * ‖t - b‖ * M) * |delta q| := by ring
      _ ≤ (2 * (‖t - b‖ + 1) * M) * |delta q| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          gcongr
          linarith [norm_nonneg (t - b)]
      _ = boundC * |delta q| := rfl
  have hpi_le : ‖value q z - (fun j => (t j : ℂ))‖ ≤ boundC * |delta q| := by
    refine (pi_norm_le_iff_of_nonneg ?_).mpr hcoord_le
    exact mul_nonneg (le_of_lt hC_pos) (abs_nonneg _)
  exact lt_of_le_of_lt hpi_le hq_eps

end Hilbert16.Blueprint
