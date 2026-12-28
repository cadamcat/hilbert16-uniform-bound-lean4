import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.TruncationWeightSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The flag presentation of a stable primitive and its prefix functions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

The charge-`κ` part of inverse-clock degree `d` of the derived charge
description is a flag presentation in the small arguments `ζ`, `Z_i ζ`, `h₀` and
the clock ratios. After the leading band `i`, the prefix function of a label is
the sum over inverse-clock degrees of the first-index extractions, weighted by
the real-analytic truncation step in `|q₀|` up to the first index `σ(i)` of
`h₀`; from `σ(i)` on `h₀` is extracted itself, only finitely many degrees enter,
and the numerical optimal order has disappeared.

Source: `07-regular.tex:449–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/-- The flag presentation of the charge-`κ`, inverse-degree-`d` part of the
derived charge description. Source: `07-regular.tex:449–476`. -/
def stablePresentation (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d : ℕ) : FlagPresentation E where
  count := m + 3
  exponent := stableExponent A
  exponent_positive := stableExponent_positive A
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_stableChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1
  factor := stableFactor Y
  factor_analytic := analyticOnNhd_stableFactor Y
  room := stableRoom (B := B) Y
  room_open := isOpen_stableRoom Y
  value := stableValue X C word Y κ d
  analytic := analyticOnNhd_stableValue X C word Y κ d

/-- The truncation cutoff rules of a stable jet: the weight of inverse-clock
degree `d` at charge `κ`, as a lifted function of the independent inputs. -/
def stableTruncationCutoff (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (c : ℕ × ℕ) : LiftedFunction (FlagLift F) (n + k) where
  Representative := FlagLift F
  tag := id
  domain := fun _ => {x | complexOrdinaryPart x ∈ E.domain}
  domain_open := fun _ => isOpen_complexOrdinaryPreimage E.domain_open
  value := fun _ x => (stableTruncationWeight X C word A E c.1 c.2 x : ℂ)
  smooth := fun _ => (contDiffOn_stableTruncationWeight X C word A E c.1 c.2).of_le le_top
  overlap := fun _ _ _ _ _ => rfl

/-- The charge of a prefix after the leading band: its leading-node entry in
units of the leading coefficient. -/
def stableCharge (A : PrimitiveFlagMap (.stable S C) D) {j : ℕ} (α : Space j) : ℕ :=
  if h : (stableLeadNode A).val < j then ⌊α ⟨(stableLeadNode A).val, h⟩ / stableLeadCoeff A⌋₊ else 0

/-- The weight of inverse-clock degree `d` at band `j`: the truncation step up
to the first index of `h₀`, one afterwards. -/
def stableBandWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (j κ d : ℕ) (x : ComplexSpace (n + k)) : ℂ :=
  if j ≤ stableInverseIndex A then (stableTruncationWeight X C word A E κ d x : ℂ) else 1

/-- The prefix function of a stable jet after the leading band: the weighted sum
over inverse-clock degrees of the first-index extractions of the charge part.
Source: `07-regular.tex:459–509`. -/
def stablePrefixValue (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) : ℂ :=
  ∑' d : ℕ, stableBandWeight X C word A E j (stableCharge A α) d x *
    (stablePresentation X C word Y (stableCharge A α) d).extract j hj α x

/-- The domain of the prefix functions at band `j`: the extraction domain of
the stable presentation (common to all charges and degrees) with bounded
arguments in the library box, where the derived coefficients have their
Gevrey bounds. -/
def stablePrefixDomain (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j : ℕ) : Set (ComplexSpace (n + k)) :=
  (stablePresentation X C word Y 0 0).extractDomain j ∩
    {x | stableBoundedPointAt Y (complexOrdinaryPart x) ∈
      stableBoundedBox S B.inputRadius B.parameterRadius}

/-- The wide domain of the extractions at band `j`: ordinary part in the chart
data's domain and evaluation point in the wide room `|Θ| < 1/2`, which contains
the extraction domain with a fixed margin in `Θ`. -/
def stableWideDomain (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j : ℕ) : Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Y.ordinaryDomain ∧
    (stablePresentation X C word Y 0 0).pointAt j x ∈ stableWideRoom (B := B) Y}

end Hilbert16.OneRateLayers
