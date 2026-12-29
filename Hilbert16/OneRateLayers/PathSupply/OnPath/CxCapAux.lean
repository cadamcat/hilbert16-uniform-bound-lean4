import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.FlagPaths.CapBound
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxDependent
/-!
# Auxiliary facts for complex caps

The reciprocal rotating exponential, and the non-cancellation of
`1/X + 1/Y` when `|X|, |Y|` are separated or both `X, Y` lie in the sector
`Re ≥ |·|/2`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply.OnPath

open Hilbert16.FlagPaths

open Set Filter
open scoped Topology

theorem half_le_cos {θ : ℝ} (hθ : |θ| ≤ 1) : 1 / 2 ≤ Real.cos θ := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  have : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
  linarith

theorem re_ge_of_im {z : ℂ} (c : ℝ) (hc : 0 < c) (h : |z.im| ≤ 1) :
    ‖(c : ℂ) * Complex.exp z‖ / 2 ≤ ((c : ℂ) * Complex.exp z).re := by
  rw [Complex.re_ofReal_mul, Complex.exp_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_exp]
  have hcos := half_le_cos h
  have hp : 0 ≤ c * Real.exp z.re := (mul_pos hc (Real.exp_pos z.re)).le
  have := mul_le_mul_of_nonneg_left hcos hp
  linarith [show c * (Real.exp z.re * Real.cos z.im) = c * Real.exp z.re * Real.cos z.im by ring]

end Hilbert16.OneRateLayers.PathSupply.OnPath
