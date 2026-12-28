import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The small arguments of a stable primitive along a flag substitution

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

Write the primary clock as `q = q₀ (1 + Θ)` with `q₀ = A₀ Z_i` for its leading
node `i`. The endpoint damping `ζ = e^{-q}`, the product `Z_i ζ`, the inverse
leading clock `h₀ = q₀⁻¹` and the ratios `Z_l / Z_i` of the later clock nodes
are strict-small shift monomials times holomorphic ordinary factors; `Θ` is a
linear form in the ratios and `h₀`. The charge-`κ` part of the derived charge
description of inverse-clock degree `d`,
`∑_{ℓ ≤ κ} c(κ, ℓ, d) ζ^{κ-ℓ} (q ζ)^ℓ q^{-d}`, is one analytic function of these
arguments on the room `|Θ| < 1/4`, with analyticity on the wider room
`|Θ| < 1/2` for Cauchy estimates. The numerical optimal order of the
inverse-clock series is interpolated by a real-analytic step in `|q₀|` at a
fixed proportion.

Source: `07-regular.tex:433–476,511–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S}

/-- The primary combination of the clock of a stable flag substitution. -/
def stablePrimary (A : PrimitiveFlagMap (.stable S C) D) : PrimaryCombination D :=
  A.primary (stable_clock_primary A).choose

/-- The leading node `i` of the stable clock. -/
def stableLeadNode (A : PrimitiveFlagMap (.stable S C) D) : Fin m :=
  (stablePrimary A).positive_leading.choose

/-- The leading coefficient `A₀` of the stable clock. -/
def stableLeadCoeff (A : PrimitiveFlagMap (.stable S C) D) : ℝ :=
  (stablePrimary A).coefficient (stableLeadNode A)

theorem stableLeadCoeff_pos (A : PrimitiveFlagMap (.stable S C) D) : 0 < stableLeadCoeff A :=
  (stablePrimary A).positive_leading.choose_spec.1

/-- The first index `σ(i)` of the inverse leading clock `h₀ = q₀⁻¹`. -/
def stableInverseIndex (A : PrimitiveFlagMap (.stable S C) D) : ℕ :=
  flagFirstIndex (F.coefficient (stableLeadNode A))

/-- The coefficient of the ratio `Z_l / Z_i` in `Θ`. -/
def stableRatioCoeff (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m) : ℝ :=
  if l = stableLeadNode A then 0 else (stablePrimary A).coefficient l / stableLeadCoeff A

/-- The ratio `Z_l / Z_i` is a used small argument. -/
def StableRatioUsed (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m) : Prop :=
  l ≠ stableLeadNode A ∧ (stablePrimary A).coefficient l ≠ 0

/-- The node of a ratio argument (index `3 + l`). -/
def stableRatioNode (t : Fin (m + 3)) (h : 3 ≤ t.val) : Fin m := ⟨t.val - 3, by omega⟩

/-- The index of the ratio argument of node `l`. -/
def stableRatioIndex (l : Fin m) : Fin (m + 3) := ⟨l.val + 3, by omega⟩

/-- Shift exponents of the small arguments: `ζ` (index 0) has the clock
coefficients `c`, `Z_i ζ` (index 1) has `c - F_i`, `h₀` (index 2) has `F_i`,
the ratio of node `l` (index `3 + l`) has `F_i - F_l`; an unused ratio slot
repeats the exponent of `ζ`. -/
def stableExponent (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) : Space m := by
  classical
  exact if t.val = 0 then (stablePrimary A).coefficient
    else if t.val = 1 then (stablePrimary A).coefficient - F.coefficient (stableLeadNode A)
    else if t.val = 2 then F.coefficient (stableLeadNode A)
    else if h : 3 ≤ t.val then
      (if StableRatioUsed A (stableRatioNode t h) then
        F.coefficient (stableLeadNode A) - F.coefficient (stableRatioNode t h)
      else (stablePrimary A).coefficient)
    else (stablePrimary A).coefficient

variable {E : FlagChartExtension D}

/-- Holomorphic ordinary factors of the small arguments: `e^{-o}` for `ζ`,
`e^{B_i - o}` for `Z_i ζ`, `e^{-B_i} / A₀` for `h₀`, `e^{B_l - B_i}` for the ratio
of node `l` (`B` the chart backgrounds, `o` the clock remainder). -/
def stableFactor {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (t : Fin (m + 3))
    (w : ComplexSpace n) : ℂ := by
  classical
  exact if t.val = 0 then Complex.exp (-Y.clock.value w)
    else if t.val = 1 then Complex.exp (E.background w (stableLeadNode A) - Y.clock.value w)
    else if t.val = 2 then Complex.exp (-E.background w (stableLeadNode A)) / (stableLeadCoeff A : ℂ)
    else if h : 3 ≤ t.val then
      (if StableRatioUsed A (stableRatioNode t h) then
        Complex.exp (E.background w (stableRatioNode t h) - E.background w (stableLeadNode A))
      else Complex.exp (-Y.clock.value w))
    else Complex.exp (-Y.clock.value w)

/-- The relative correction `Θ = ∑_l (c_l / A₀) (Z_l / Z_i) + o h₀` of the clock, `q = q₀ (1 + Θ)` with
`q₀ = A₀ Z_i` and `h₀ = q₀⁻¹` (the argument of slot 2 is `e^{-B_i} Z^{F_i} / A₀ = 1 / (A₀ Z_i)`), as a
linear form in the small arguments. Source: `07-regular.tex:436–445`. -/
def stableTheta {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l) +
    Y.clock.value y.2 * y.1 2

/-- The complexified bounded arguments at a complex ordinary point. -/
def stableBoundedPointAt {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (w : ComplexSpace n) : StableBoundedPoint S :=
  (stableComplexLayout C (fun j => (Y.bounded j).value w)).2

/-- The room of the stable presentation: ordinary part in the chart data's
domain, bounded arguments in the doubled library box and `|Θ| < 1/4`. -/
def stableRoom {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) :
    Set ((Fin (m + 3) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ∧
    ‖stableTheta Y y‖ < 1 / 4}

/-- The wider room `|Θ| < 1/2` of the stable value, which keeps a fixed margin
around the room for Cauchy estimates. -/
def stableWideRoom {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) :
    Set ((Fin (m + 3) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ∧
    ‖stableTheta Y y‖ < 1 / 2}

/-- The charge-`κ`, inverse-clock-degree-`d` part of the derived charge
description, `∑_{ℓ ≤ κ} c(κ, ℓ, d) ζ^{κ-ℓ} (A₀ (Z_i ζ) (1 + Θ))^ℓ (h₀ (1 + Θ)⁻¹)^d`,
as a function of the small arguments and the ordinary inputs. -/
def stableValue (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ ℓ ∈ Finset.range (κ + 1),
    stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y y.2) *
      y.1 0 ^ (κ - ℓ) * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ ℓ *
      (y.1 2 * (1 + stableTheta Y y)⁻¹) ^ d

/-- The modulus `|q₀| = A₀ |Z_i|` of the leading clock. -/
def stableLeadModulus (E : FlagChartExtension D) (A : PrimitiveFlagMap (.stable S C) D)
    (x : ComplexSpace (n + k)) : ℝ :=
  stableLeadCoeff A * ‖flagScales E x (stableLeadNode A)‖

/-- The proportion of the optimal inverse-clock order for charges up to `κ`:
admissible for the remainder of the charge description and small against the
Gevrey constant of the derived coefficients on the enlarged library box. -/
def stableProportion (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    (κ : ℕ) : ℝ :=
  min (X.remainder κ).choose
    (1 / (8 * (exists_stableJetCoefficient_gevrey_wide X C word κ).choose))

/-- The interpolation weight of the inverse-clock degree `d` at charge `κ`: the
real-analytic step in `p_κ |q₀| - d`, close to one below the optimal order and
doubly exponentially small above it. -/
def stableTruncationWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (κ d : ℕ) (x : ComplexSpace (n + k)) : ℝ :=
  analyticStep (stableProportion X C word κ * stableLeadModulus E A x - d)

end Hilbert16.OneRateLayers
