import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
/-!
# A real-analytic step with doubly exponential tails

`σ(v) = 1 / (1 + exp (-2 sinh v))` is real analytic, increasing, with values in
`(0, 1)`, and tends to `0` and `1` doubly exponentially as `v → ∓∞`. It is the
interpolation profile of numerical truncation orders: raw functions of a packet
are real analytic, so the interpolation between local holomorphic expressions
uses this profile instead of compactly supported bumps.

Source: `03-separation.tex:174–204`; `07-regular.tex:511–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- The real-analytic step profile. -/
def analyticStep (v : ℝ) : ℝ := 1 / (1 + Real.exp (-2 * Real.sinh v))

/-- The holomorphic extension of the step profile, used on the strip
`|Im v| ≤ π/4` where it is bounded with the same decay. -/
def analyticStepC (v : ℂ) : ℂ := 1 / (1 + Complex.exp (-2 * Complex.sinh v))

end Hilbert16.OneRateLayers
