import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Charge descriptions of a stable passage

On the clock sector the stable passage has, for every charge budget, a finite
description by powers of the endpoint damping `P = e^{-q}` and an optimally
truncated Gevrey-1 series in the inverse clock, with no outside power of the
clock: the stable case of Lemma regular-charges has only `ℓ = 0`. The
coefficients are holomorphic functions of the bounded arguments alone.
Source: `07-regular.tex:138–183,398–429`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The truncated finite stable charge description: charges through `K` and
inverse-clock degree below `J`. -/
def stableChargeSum {S : StableSpec} (coefficient : ℕ → ℕ → StableBoundedPoint S → ℂ)
    (K J : ℕ) (q : ℂ) (w : StableBoundedPoint S) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), Complex.exp (-(k : ℂ) * q) *
    ∑ j ∈ Finset.range J, coefficient k j w * q⁻¹ ^ j

/-- Flag-independent charge coefficients of the actual stable passage. The
coefficient of charge `k` and inverse-clock degree `j` is a holomorphic function
of the bounded arguments, Gevrey-1 in `j` with constants depending only on the
charge. For every charge budget, an optimal truncation at any integer order
between two fixed proportions of the clock modulus describes the actual passage
up to the next charge and an exponentially small error, on the sector and the
library box; this holds for every proportion up to a fixed one, with the sector
and the constants depending on it. It is read off from the approximate endpoint
`T^{[J]}(1, P exp(∫₀¹ b^{[J]}) (T^{[J]}(0, ·))⁻¹(v_in))` of the slow graph/fiber
normalization by Taylor expansion in `P`.
Source: `07-regular.tex:138–183,305–332,398–429`. -/
structure StableChargeDescription {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} (Φ : StableComplexPassage B) where
  coefficient : ℕ → ℕ → StableBoundedPoint S → ℂ
  analytic : ∀ k j, AnalyticOnNhd ℂ (coefficient k j)
    (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
  gevrey : ∀ k, ∃ G : ℝ, 0 < G ∧ ∀ j w,
    w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) →
      ‖coefficient k j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  remainder : ∀ K : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q ∈ clockSector threshold slope,
      ∀ w ∈ stableBoundedBox S B.inputRadius B.parameterRadius,
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖Φ.output q w - stableChargeSum coefficient K J q w‖ ≤
          constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
            Real.exp (-(decay * ‖q‖)))

end Hilbert16.OneRateLayers
