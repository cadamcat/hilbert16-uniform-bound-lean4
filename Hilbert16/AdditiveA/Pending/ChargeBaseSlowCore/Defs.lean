import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-!
# The fringe, formal and infinite-anchor coefficients built from the factors of one charge

From outer and inner factors of one charge coefficient (`SlowChargeFactors`):

* the fringe coefficient of `Q⁻¹ ^ j` is the product `outer j · inner` (one prefactor `1`);
* the canonical formal coefficient of `Q⁻¹ ^ jQ q⁻¹ ^ jq ζ ^ κ` is the Taylor coefficient at `ζ = 0`
  of the Cauchy product `∑_{k ≤ jq} outerFormal jQ k · innerFormal (jq - k)`;
* the infinite-anchor profile coefficient of `ζ₀ ^ α₀ ζ₁ ^ α₁` is the Cauchy product of the
  `(ζ₀, ζ₁)`-Taylor coefficients of `outer jQ` at `(0, 0, ζ')` with the infinite-anchor jets.

Source: `06-additive.tex:1005–1020,1173–1196,1299–1335`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- The fringe coefficient of `Q⁻¹ ^ j` at the anchor `R`: outer coefficient times inner factor. -/
def fringeCoeff (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (j : ℕ) (R : ℝ) (q : ℂ)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) : ℂ :=
  Φ.outer j q ζ w * Φ.inner R q (ζ 0) w

/-- The coefficient of `q⁻¹ ^ jq` of the formal fringe coefficient of `Q⁻¹ ^ jQ`, as a function of
the small arguments and the bounded arguments. -/
def formalProduct (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ jq : ℕ)
    (p : (Fin 5 → ℂ) × ComplexSpace a) : ℂ :=
  ∑ k ∈ Finset.range (jq + 1), Φ.outerFormal jQ k p.1 p.2 * Φ.innerFormal (jq - k) (p.1 0) p.2

/-- The canonical formal coefficient of `Q⁻¹ ^ jQ q⁻¹ ^ jq ζ ^ κ`. -/
def formalCoeff (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ jq : ℕ) (κ : Fin 5 → ℕ)
    (w : ComplexSpace a) : ℂ :=
  smallTaylorCoeff (Φ.formalProduct jQ jq) (0, w) κ

/-- The outer coefficient of `Q⁻¹ ^ jQ` as a function of the two profile ratios `(ζ₀, ζ₁)` and the
bounded arguments, the inner clock and the other small arguments `ζ'` kept. -/
def outerSlice (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ : ℕ) (q : ℂ)
    (ζ' : Fin 3 → ℂ) (p : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  Φ.outer jQ q ![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2] p.2

/-- The infinite-anchor profile coefficient of `ζ₀ ^ α₀ ζ₁ ^ α₁` of the fringe coefficient of
`Q⁻¹ ^ jQ`, with the other small arguments `ζ'` kept. -/
def infiniteCoeff (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ : ℕ) (α : Fin 2 → ℕ)
    (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ i ∈ Finset.range (α 0 + 1),
    smallTaylorCoeff (Φ.outerSlice jQ q ζ') (0, w) ![i, α 1] * Φ.innerInfinite (α 0 - i) q w

end SlowChargeFactors

end Hilbert16.AdditiveA
