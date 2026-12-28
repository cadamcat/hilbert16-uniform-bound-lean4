import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # The exponential dominates a fixed polynomial far out -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter
open scoped Topology

/-- Every fixed multiple of a fixed power of `1 + f` is at most `exp f` for all large `f`.

Proof sketch. `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p` gives
`f^p exp (-f) → 0`, so eventually `|C| 2^p f^p exp (-f) ≤ 1`. For `f ≥ 1`, `1 + f ≤ 2 f`, so
`C (1 + f)^p ≤ |C| 2^p f^p ≤ exp f` (`pow_le_pow_left₀`, `mul_pow`, `Real.exp_neg`,
`Real.exp_pos`). Take `L` from `eventually_atTop` of the conjunction with `eventually_ge_atTop 1`. -/
theorem exists_exp_dominates (C : ℝ) (p : ℕ) :
    ∃ L : ℝ, ∀ f : ℝ, L ≤ f → C * (1 + f) ^ p ≤ Real.exp f := by
  have hdecay : Tendsto (fun f : ℝ => f ^ p * Real.exp (-f)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
  have hsmall : ∀ᶠ f : ℝ in atTop,
      |C| * 2 ^ p * (f ^ p * Real.exp (-f)) < 1 := by
    have hlim : |C| * (2 : ℝ) ^ p * 0 < 1 := by simp
    simpa only [mul_zero] using
      (hdecay.const_mul (|C| * (2 : ℝ) ^ p)).eventually (gt_mem_nhds hlim)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hsmall
  refine ⟨max L 1, ?_⟩
  intro f hf
  have hfL : L ≤ f := le_trans (le_max_left L 1) hf
  have hf1 : 1 ≤ f := le_trans (le_max_right L 1) hf
  have hf0 : 0 ≤ f := by linarith
  have hpow : (1 + f) ^ p ≤ 2 ^ p * f ^ p := by
    calc
      (1 + f) ^ p ≤ (2 * f) ^ p :=
        pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = 2 ^ p * f ^ p := mul_pow 2 f p
  have hprod : C * (1 + f) ^ p * Real.exp (-f) ≤
      |C| * 2 ^ p * (f ^ p * Real.exp (-f)) := by
    calc
      C * (1 + f) ^ p * Real.exp (-f) ≤
          (|C| * (1 + f) ^ p) * Real.exp (-f) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (by linarith : 0 ≤ 1 + f) p))
          (Real.exp_pos (-f)).le
      _ ≤ (|C| * (2 ^ p * f ^ p)) * Real.exp (-f) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
          (Real.exp_pos (-f)).le
      _ = |C| * 2 ^ p * (f ^ p * Real.exp (-f)) := by ring
  have hprod_le : C * (1 + f) ^ p * Real.exp (-f) ≤ 1 :=
    hprod.trans (hL f hfL).le
  have hexpcancel : Real.exp f * Real.exp (-f) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmain : C * (1 + f) ^ p * Real.exp (-f) ≤ Real.exp f * Real.exp (-f) := by
    rw [hexpcancel]
    exact hprod_le
  exact (mul_le_mul_iff_left₀ (Real.exp_pos (-f))).mp hmain

end Hilbert16.OneRateLayers.PathSupply
