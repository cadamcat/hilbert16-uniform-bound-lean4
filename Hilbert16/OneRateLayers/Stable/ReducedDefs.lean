import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The reduced endpoint family of a stable passage

Treating the endpoint damping `P = e^{-q}` and the inverse clock `h = 1/q` as
independent small variables gives a holomorphic reduced endpoint family: the
approximate endpoint `T^{[J]}(1, P exp(∫₀¹ b^{[J]}) (T^{[J]}(0, ·))⁻¹(v_in))`
of the slow graph/fiber normalization. It is written in the three variables of
the layer case `(ζ, Q, h)` and does not depend on the clock-weighted variable
`Q`: the stable endpoint has no accumulated balanced drift.
Source: `07-regular.tex:138–183,398–429`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The truncated charge sum with outside clock powers `q^l`, `l ≤ k`, in the
form of the layer case. -/
def stableTripleChargeSum {S : StableSpec} (coefficient : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ)
    (K J : ℕ) (q : ℂ) (w : StableBoundedPoint S) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), Complex.exp (-(k : ℂ) * q) *
    ∑ l ∈ Finset.range (k + 1), q ^ l *
      ∑ j ∈ Finset.range J, coefficient k l j w * q⁻¹ ^ j

/-- The reduced endpoint family of the stable passage. For a charge budget `K`
and a slow truncation order `J`, the approximate endpoint with the endpoint
damping `ζ` and the inverse clock `h` treated as independent small variables;
it does not depend on the middle variable `Q`. It is bounded on a dummy
inverse-clock disk of radius proportional to `1 / J`, its Taylor coefficients do
not depend on larger budgets or orders, and on the actual values `ζ = e^{-q}`,
`h = 1/q` with a proportional order it describes the actual passage up to an
exponentially small error. Source: `07-regular.tex:398–429`. -/
structure StableReducedFamily {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} (Φ : StableComplexPassage B) where
  radius : ℕ → ℝ
  radius_positive : ∀ K, 0 < radius K
  dummy : ℕ → ℝ
  dummy_positive : ∀ K, 0 < dummy K
  bound : ℕ → ℝ
  value : ℕ → ℕ → ℂ × ℂ × ℂ → StableBoundedPoint S → ℂ
  analytic : ∀ K J, AnalyticOnNhd ℂ (Function.uncurry (value K J))
    (reducedPolydisc (radius K) (dummy K) J ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
  bounded : ∀ K J x w, x ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) →
    ‖value K J x w‖ ≤ bound K
  order_consistent : ∀ K J J', J ≤ J' →
    ∀ w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius),
    ∃ C : ℝ, ∀ x ∈ reducedPolydisc (radius K) (dummy K) J',
      ‖value K J x w - value K J' x w‖ ≤ C * ‖x.2.2‖ ^ J
  charge_consistent : ∀ K K' J, K ≤ K' →
    ∀ w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius),
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : ℂ × ℂ × ℂ, ‖x.1‖ < ε → ‖x.2.1‖ < ε → ‖x.2.2‖ < ε →
      ‖value K J x w - value K' J x w‖ ≤ C * (max ‖x.1‖ ‖x.2.1‖) ^ (K + 1)
  middle_free : ∀ K J (x : ℂ × ℂ × ℂ) (Q : ℂ) w, value K J (x.1, Q, x.2.2) w = value K J x w
  comparison : ∀ K : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q ∈ clockSector threshold slope,
      ∀ w ∈ stableBoundedBox S B.inputRadius B.parameterRadius,
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖Φ.output q w - value K J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w‖ ≤
          constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
            Real.exp (-(decay * ‖q‖)))

end Hilbert16.OneRateLayers
