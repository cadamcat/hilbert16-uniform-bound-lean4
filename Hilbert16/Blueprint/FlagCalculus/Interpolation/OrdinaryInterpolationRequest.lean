import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryInterpolationRequest`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- A finite interpolation request fixes the ordinary slack, pole-free
strip, matched jet order, target-error order, and later derivative demand.
The preserved order is strictly below the correction and remainder orders.
Source: 04-calculus.tex:695–709,729–745,751–786. -/
structure OrdinaryInterpolationRequest (n : ℕ) (b : Space n) where
  room : OrdinaryRoom n b
  lowerOrder : ℕ
  matchOrder : ℕ
  errorOrder : ℕ
  derivativeOrder : ℕ
  error_margin : lowerOrder + 2 < errorOrder
  matched_remainder : errorOrder ≤ matchOrder + 1
  width : ℝ
  width_positive : 0 < width
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  targetError : ℝ
  targetError_nonnegative : 0 ≤ targetError
