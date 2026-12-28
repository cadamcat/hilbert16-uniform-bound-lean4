import Mathlib.Analysis.Calculus.DSlope
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
/-!
# The entire cap: definitions

The cap of an exponential gap `X` by a cap value `Y` is `Y (1 - e^(-X/Y))`.
With `ζ = X / Y` it equals `X φ(ζ)`, where `φ(ζ) = (1 - e^(-ζ)) / ζ` is entire
(`φ(0) = 1`). The first form controls the cap when `|X|` is not small against
`|Y|`, the second when it is. Source: 02-flags.tex:309–314,426–447,521–533.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The entire function `(1 - e^(-ζ)) / ζ`, equal to `1` at the origin. -/
def capPhi : ℂ → ℂ := dslope (fun ζ : ℂ => 1 - Complex.exp (-ζ)) 0

/-- The relative jet constant of a cap value `c e^G` with `|G^(t)| ≤ M`. -/
def capLambda (S : ℕ) (M : ℝ) : ℝ := (S.factorial : ℝ) * 4 ^ S * (1 + M) ^ S

/-- The constant of the jet bound of the entire cap. -/
def capCoreConst (S : ℕ) : ℝ := 16 * 32 ^ S * (S.factorial : ℝ) ^ 2 * 2 ^ ((S + 1) * S)

theorem capLambda_one_le (S : ℕ) {M : ℝ} (hM : 0 ≤ M) : 1 ≤ capLambda S M := by
  unfold capLambda
  have h1 : (1 : ℝ) ≤ S.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
  have h2 : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (1 + M) ^ S := one_le_pow₀ (by linarith)
  have := mul_le_mul h1 h2 zero_le_one (by positivity)
  nlinarith

theorem capCoreConst_nonneg (S : ℕ) : 0 ≤ capCoreConst S := by
  unfold capCoreConst; positivity

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
