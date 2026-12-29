import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Integrals of slow profiles along an action segment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/-- The constant of the slow integral of one nonzero exponent. -/
def slowIntegralConstant (e : ℝ) : ℝ :=
  if e < 0 then (5 : ℝ) ^ (1 - e) / (-e) else max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e)) * 2 ^ e / e

/- Proof sketch. Put `N τ = a + τ b`. Positive `e`: `(g/B)^e / g = g^(e-1) / B^e ≤
max (2^(e-1)) (5^(1-e)) N^(e-1) / B^e` (monotonicity of `rpow` in the base, separately for
`e ≥ 1` and `e < 1`); the boundary function `K τ = M c₊ (N τ ^ e - a ^ e) / (e B^e)` with
`c₊ = max …` has derivative `M c₊ N^(e-1) b / B^e ≥ ‖h τ‖` and `K 1 ≤ M c₊ (2B)^e / (e B^e)`.
Negative `e = -r`: `(a/g)^r / g ≤ 5^(r+1) a^r N^(-r-1)` and `K τ = M 5^(r+1) a^r (a^(-r) -
N τ^(-r)) / r ≤ M 5^(r+1) / r`. Conclude with
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` applied to `τ ↦ φ τ - φ 0` on
`[0, 1]` (continuity from `hφ`). -/

end Hilbert16.AdditiveA
