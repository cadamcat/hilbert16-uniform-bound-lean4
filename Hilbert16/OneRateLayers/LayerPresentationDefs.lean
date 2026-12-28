import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
/-!
# The small arguments of a layer primitive along a flag substitution

Write the primary clock as `q = q₀ (1 + Θ)` with `q₀ = A₀ Z_i` for its leading
node `i`. The layer exponential `ζ = e^{-q}`, the product `Z_i ζ`, the inverse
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
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S}

/-- The primary combination of the clock of a layer flag substitution. -/
def layerPrimary (A : PrimitiveFlagMap (.layer S C) D) : PrimaryCombination D :=
  A.primary (layer_clock_primary A).choose

/-- The leading node `i` of the layer clock. -/
def layerLeadNode (A : PrimitiveFlagMap (.layer S C) D) : Fin m :=
  (layerPrimary A).positive_leading.choose

/-- The leading coefficient `A₀` of the layer clock. -/
def layerLeadCoeff (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  (layerPrimary A).coefficient (layerLeadNode A)

theorem layerLeadCoeff_pos (A : PrimitiveFlagMap (.layer S C) D) : 0 < layerLeadCoeff A :=
  (layerPrimary A).positive_leading.choose_spec.1

/-- The first index `σ(i)` of the inverse leading clock `h₀ = q₀⁻¹`. -/
def layerInverseIndex (A : PrimitiveFlagMap (.layer S C) D) : ℕ :=
  flagFirstIndex (F.coefficient (layerLeadNode A))

/-- The coefficient of the ratio `Z_l / Z_i` in `Θ`. -/
def layerRatioCoeff (A : PrimitiveFlagMap (.layer S C) D) (l : Fin m) : ℝ :=
  if l = layerLeadNode A then 0 else (layerPrimary A).coefficient l / layerLeadCoeff A

/-- The ratio `Z_l / Z_i` is a used small argument. -/
def LayerRatioUsed (A : PrimitiveFlagMap (.layer S C) D) (l : Fin m) : Prop :=
  l ≠ layerLeadNode A ∧ (layerPrimary A).coefficient l ≠ 0

/-- The node of a ratio argument (index `3 + l`). -/
def layerRatioNode (t : Fin (m + 3)) (h : 3 ≤ t.val) : Fin m := ⟨t.val - 3, by omega⟩

/-- The index of the ratio argument of node `l`. -/
def layerRatioIndex (l : Fin m) : Fin (m + 3) := ⟨l.val + 3, by omega⟩

/-- Shift exponents of the small arguments: `ζ` (index 0) has the clock
coefficients `c`, `Z_i ζ` (index 1) has `c - F_i`, `h₀` (index 2) has `F_i`,
the ratio of node `l` (index `3 + l`) has `F_i - F_l`; an unused ratio slot
repeats the exponent of `ζ`. -/
def layerExponent (A : PrimitiveFlagMap (.layer S C) D) (t : Fin (m + 3)) : Space m := by
  classical
  exact if t.val = 0 then (layerPrimary A).coefficient
    else if t.val = 1 then (layerPrimary A).coefficient - F.coefficient (layerLeadNode A)
    else if t.val = 2 then F.coefficient (layerLeadNode A)
    else if h : 3 ≤ t.val then
      (if LayerRatioUsed A (layerRatioNode t h) then
        F.coefficient (layerLeadNode A) - F.coefficient (layerRatioNode t h)
      else (layerPrimary A).coefficient)
    else (layerPrimary A).coefficient

variable {E : FlagChartExtension D}

/-- Holomorphic ordinary factors of the small arguments: `e^{-o}` for `ζ`,
`e^{B_i - o}` for `Z_i ζ`, `e^{-B_i} / A₀` for `h₀`, `e^{B_l - B_i}` for the ratio
of node `l` (`B` the chart backgrounds, `o` the clock remainder). -/
def layerFactor {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (t : Fin (m + 3))
    (w : ComplexSpace n) : ℂ := by
  classical
  exact if t.val = 0 then Complex.exp (-Y.clock.value w)
    else if t.val = 1 then Complex.exp (E.background w (layerLeadNode A) - Y.clock.value w)
    else if t.val = 2 then Complex.exp (-E.background w (layerLeadNode A)) / (layerLeadCoeff A : ℂ)
    else if h : 3 ≤ t.val then
      (if LayerRatioUsed A (layerRatioNode t h) then
        Complex.exp (E.background w (layerRatioNode t h) - E.background w (layerLeadNode A))
      else Complex.exp (-Y.clock.value w))
    else Complex.exp (-Y.clock.value w)

/-- The relative correction `Θ = ∑_l (c_l / A₀) (Z_l / Z_i) + o h₀` of the clock, `q = q₀ (1 + Θ)` with
`q₀ = A₀ Z_i` and `h₀ = q₀⁻¹` (the argument of slot 2 is `e^{-B_i} Z^{F_i} / A₀ = 1 / (A₀ Z_i)`), as a
linear form in the small arguments. Source: `07-regular.tex:436–445`. -/
def layerTheta {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l) +
    Y.clock.value y.2 * y.1 2

/-- The complexified bounded arguments at a complex ordinary point. -/
def layerBoundedPointAt {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) : LayerBoundedPoint S :=
  (layerComplexLayout C (fun j => (Y.bounded j).value w)).2

/-- The room of the layer presentation: ordinary part in the chart data's
domain, bounded arguments in the doubled library box and `|Θ| < 1/4`. -/
def layerRoom {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    Set ((Fin (m + 3) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    layerBoundedPointAt Y y.2 ∈
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) ∧
    ‖layerTheta Y y‖ < 1 / 4}

/-- The wider room `|Θ| < 1/2` of the layer value, which keeps a fixed margin
around the room for Cauchy estimates. -/
def layerWideRoom {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    Set ((Fin (m + 3) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    layerBoundedPointAt Y y.2 ∈
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) ∧
    ‖layerTheta Y y‖ < 1 / 2}

/-- The charge-`κ`, inverse-clock-degree-`d` part of the derived charge
description, `∑_{ℓ ≤ κ} c(κ, ℓ, d) ζ^{κ-ℓ} (A₀ (Z_i ζ) (1 + Θ))^ℓ (h₀ (1 + Θ)⁻¹)^d`,
as a function of the small arguments and the ordinary inputs. -/
def layerValue (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ ℓ ∈ Finset.range (κ + 1),
    layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2) *
      y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta Y y)) ^ ℓ *
      (y.1 2 * (1 + layerTheta Y y)⁻¹) ^ d

/-- The modulus `|q₀| = A₀ |Z_i|` of the leading clock. -/
def layerLeadModulus (E : FlagChartExtension D) (A : PrimitiveFlagMap (.layer S C) D)
    (x : ComplexSpace (n + k)) : ℝ :=
  layerLeadCoeff A * ‖flagScales E x (layerLeadNode A)‖

/-- The proportion of the optimal inverse-clock order for charges up to `κ`:
admissible for the remainder of the charge description and small against the
Gevrey constant of the derived coefficients on the enlarged library box. -/
def layerProportion (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    (κ : ℕ) : ℝ :=
  min (X.remainder κ).choose
    (1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose))

/-- The interpolation weight of the inverse-clock degree `d` at charge `κ`: the
real-analytic step in `p_κ |q₀| - d`, close to one below the optimal order and
doubly exponentially small above it. -/
def layerTruncationWeight (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D)
    (κ d : ℕ) (x : ComplexSpace (n + k)) : ℝ :=
  analyticStep (layerProportion X C word κ * layerLeadModulus E A x - d)

end Hilbert16.OneRateLayers
