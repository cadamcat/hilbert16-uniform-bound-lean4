import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.TripleCoefficients
/-!
# Charge descriptions and reduced endpoint families of a layer passage

The actual layer passage, with its clock complexified on a logarithmic sector
and its bounded arguments complexified on a fixed box, is one holomorphic
function. On that sector it has, for every charge budget, a finite description
by powers of the layer exponential, outside powers of the clock, and an
optimally truncated Gevrey-1 series in the inverse clock. The coefficients are
holomorphic functions of the bounded arguments alone; no flag, anchor or
numerical cutoff enters them. The description is read off from a reduced
endpoint family in which the layer exponential, the clock-weighted layer
exponential and the inverse clock are independent small variables.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The truncated finite charge description: charges through `K`, outside
clock degree at most the charge, and inverse-clock degree below `J`. -/
def layerChargeSum {S : LayerSpec} (coefficient : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ)
    (K J : ℕ) (q : ℂ) (w : LayerBoundedPoint S) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), Complex.exp (-(k : ℂ) * q) *
    ∑ l ∈ Finset.range (k + 1), q ^ l *
      ∑ j ∈ Finset.range J, coefficient k l j w * q⁻¹ ^ j

/-- Flag-independent charge coefficients of the actual passage. The coefficient
of charge `k`, outside clock degree `l` and inverse-clock degree `j` is a
holomorphic function of the bounded arguments, Gevrey-1 in `j` with constants
depending only on the charge. For every charge budget, an optimal truncation
at any integer order between two fixed proportions of the clock modulus
describes the actual passage up to the next charge and an exponentially small
error, on the sector and the library box; this holds for every proportion up to
a fixed one, with the sector and the constants depending on it.
Source: `07-regular.tex:138–183,184–303,305–429`. -/
structure LayerChargeDescription {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} (Φ : LayerComplexPassage B) where
  coefficient : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ
  analytic : ∀ k l j, AnalyticOnNhd ℂ (coefficient k l j)
    (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
  outside_degree : ∀ k l j, k < l → coefficient k l j = 0
  gevrey : ∀ k, ∃ G : ℝ, 0 < G ∧ ∀ l j w,
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
      ‖coefficient k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  remainder : ∀ K : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q ∈ clockSector threshold slope,
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖Φ.output q w - layerChargeSum coefficient K J q w‖ ≤
          constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
            Real.exp (-(decay * ‖q‖)))

/-- The reduced polydisc: layer exponential `ζ` and clock-weighted layer
exponential `Q` below `ρ`, inverse clock below `r / (J + 1)`. -/
def reducedPolydisc (ρ r : ℝ) (J : ℕ) : Set (ℂ × ℂ × ℂ) :=
  {x | ‖x.1‖ < ρ ∧ ‖x.2.1‖ < ρ ∧ ‖x.2.2‖ < r / (J + 1)}

/-- The reduced endpoint family of the passage. For a charge budget `K` and a
slow truncation order `J`, the endpoint output of the normalized passage with
the layer exponential `P`, the clock-weighted exponential `q P` and the inverse
clock `h` treated as independent small variables `(ζ, Q, h)`: input inverse at
slow time zero with right layers `d ζ ^ b`, balanced drift `Q ζ ^ (k - 1)` at
charge `k`, output transform at slow time one with left layers `e ζ ^ a`, and
the endpoint base-flow operation. It is bounded on a dummy inverse-clock disk
of radius proportional to `1 / J`, its Taylor coefficients do not depend on
larger budgets or orders, and on the actual values `ζ = e ^ {-q}`, `Q = q ζ`,
`h = 1 / q` with a proportional order it describes the actual passage up to
the next charge and an exponentially small error.
Source: `07-regular.tex:305–429`. -/
structure LayerReducedFamily {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} (Φ : LayerComplexPassage B) where
  radius : ℕ → ℝ
  radius_positive : ∀ K, 0 < radius K
  dummy : ℕ → ℝ
  dummy_positive : ∀ K, 0 < dummy K
  bound : ℕ → ℝ
  value : ℕ → ℕ → ℂ × ℂ × ℂ → LayerBoundedPoint S → ℂ
  analytic : ∀ K J, AnalyticOnNhd ℂ (Function.uncurry (value K J))
    (reducedPolydisc (radius K) (dummy K) J ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
  bounded : ∀ K J x w, x ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
    ‖value K J x w‖ ≤ bound K
  order_consistent : ∀ K J J', J ≤ J' →
    ∀ w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ∃ C : ℝ, ∀ x ∈ reducedPolydisc (radius K) (dummy K) J',
      ‖value K J x w - value K J' x w‖ ≤ C * ‖x.2.2‖ ^ J
  charge_consistent : ∀ K K' J, K ≤ K' →
    ∀ w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : ℂ × ℂ × ℂ, ‖x.1‖ < ε → ‖x.2.1‖ < ε → ‖x.2.2‖ < ε →
      ‖value K J x w - value K' J x w‖ ≤ C * (max ‖x.1‖ ‖x.2.1‖) ^ (K + 1)
  comparison : ∀ K : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q ∈ clockSector threshold slope,
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖Φ.output q w - value K J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w‖ ≤
          constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
            Real.exp (-(decay * ‖q‖)))

end Hilbert16.OneRateLayers
