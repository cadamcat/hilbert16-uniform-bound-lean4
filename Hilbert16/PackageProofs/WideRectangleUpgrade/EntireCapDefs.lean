import Mathlib.Analysis.SpecialFunctions.Exp
/-!
The entire cap of a free gap `x` by a free-child scale `y`,
`y (1 - exp (-x / y))`. On the positive reals it is comparable with
`min x y`, and it is entire in `x` and in the exponential `y`.
Source: 02-flags.tex:305–320, 429–487.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade

/-- The entire cap of a free gap `x` by a free-child scale `y`. -/
noncomputable def entireCappedGap (x y : ℂ) : ℂ := y * (1 - Complex.exp (-(x / y)))

end Hilbert16.PackageProofs.WideRectangleUpgrade
