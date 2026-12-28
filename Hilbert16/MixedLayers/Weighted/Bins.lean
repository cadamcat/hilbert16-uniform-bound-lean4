import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-!
# Dyadic bins and their smooth partition of unity

Frozen cutoffs and orders are chosen on fixed-factor bins of a positive modulus `t`
(`08-mixed.tex:1215–1219`): the bin `p ∈ ℤ` is `t ∈ [2^{p-1}, 2^{p+1}]`, and the bins are glued by
the smooth partition of unity `ψ_p(t) = φ(log₂ t - p)` with `φ(u) = s(u + 1) - s(u)`, `s` the smooth
transition from `0` (at `u ≤ 0`) to `1` (at `u ≥ 1`). The sum over `p` telescopes to `1` on `t > 0`,
and at most three bins meet any point.

Source: `08-mixed.tex:1215–1219`; `06-additive.tex:1436–1446`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The bump of the dyadic partition: `φ(u) = s(u + 1) - s(u)`, supported in `(-1, 1)`. -/
def binBump (u : ℝ) : ℝ := Real.smoothTransition (u + 1) - Real.smoothTransition u

/-- The weight of the dyadic bin `p` at a positive modulus `t`. -/
def binWeight (p : ℤ) (t : ℝ) : ℝ := binBump (Real.logb 2 t - p)

/-- The enlarged dyadic bin `[2^{p-2}, 2^{p+2}]`, which contains the bins meeting the support of
`binWeight p` with a margin. -/
def binRange (p : ℤ) : Set ℝ := Set.Icc ((2 : ℝ) ^ (p - 2)) ((2 : ℝ) ^ (p + 2))

/-- The open dyadic annulus `(2^{p-1}, 2^{p+1})`: only the bins `p - 1, p, p + 1` have weights that
do not vanish there. -/
def binOpen (p : ℤ) : Set ℝ := Set.Ioo ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1))

end Hilbert16.MixedLayers
