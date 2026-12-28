import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.LayerFactorAnalytic
import Hilbert16.OneRateLayers.Pending.LayerRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerValueAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.Pending.TruncationWeightSmooth
/-!
# The flag presentation of a layer primitive and its prefix functions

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
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/-- The flag presentation of the charge-`κ`, inverse-degree-`d` part of the
derived charge description. Source: `07-regular.tex:449–476`. -/
def layerPresentation (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) : FlagPresentation E where
  count := m + 3
  exponent := layerExponent A
  exponent_positive := layerExponent_positive A
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_layerChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1
  factor := layerFactor Y
  factor_analytic := analyticOnNhd_layerFactor Y
  room := layerRoom (B := B) Y
  room_open := isOpen_layerRoom Y
  value := layerValue X C word Y κ d
  analytic := analyticOnNhd_layerValue X C word Y κ d

/-- The truncation cutoff rules of a layer jet: the weight of inverse-clock
degree `d` at charge `κ`, as a lifted function of the independent inputs. -/
def layerTruncationCutoff (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D)
    (c : ℕ × ℕ) : LiftedFunction (FlagLift F) (n + k) where
  Representative := FlagLift F
  tag := id
  domain := fun _ => {x | complexOrdinaryPart x ∈ E.domain}
  domain_open := fun _ => isOpen_complexOrdinaryPreimage E.domain_open
  value := fun _ x => (layerTruncationWeight X C word A E c.1 c.2 x : ℂ)
  smooth := fun _ => (contDiffOn_layerTruncationWeight X C word A E c.1 c.2).of_le le_top
  overlap := fun _ _ _ _ _ => rfl

/-- The charge of a prefix after the leading band: its leading-node entry in
units of the leading coefficient. -/
def layerCharge (A : PrimitiveFlagMap (.layer S C) D) {j : ℕ} (α : Space j) : ℕ :=
  if h : (layerLeadNode A).val < j then ⌊α ⟨(layerLeadNode A).val, h⟩ / layerLeadCoeff A⌋₊ else 0

/-- The weight of inverse-clock degree `d` at band `j`: the truncation step up
to the first index of `h₀`, one afterwards. -/
def layerBandWeight (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D)
    (j κ d : ℕ) (x : ComplexSpace (n + k)) : ℂ :=
  if j ≤ layerInverseIndex A then (layerTruncationWeight X C word A E κ d x : ℂ) else 1

/-- The prefix function of a layer jet after the leading band: the weighted sum
over inverse-clock degrees of the first-index extractions of the charge part.
Source: `07-regular.tex:459–509`. -/
def layerPrefixValue (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) : ℂ :=
  ∑' d : ℕ, layerBandWeight X C word A E j (layerCharge A α) d x *
    (layerPresentation X C word Y (layerCharge A α) d).extract j hj α x

/-- The domain of the prefix functions at band `j`: the extraction domain of
the layer presentation (common to all charges and degrees) with bounded
arguments in the library box, where the derived coefficients have their
Gevrey bounds. -/
def layerPrefixDomain (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : ℕ) : Set (ComplexSpace (n + k)) :=
  (layerPresentation X C word Y 0 0).extractDomain j ∩
    {x | layerBoundedPointAt Y (complexOrdinaryPart x) ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius}

/-- The wide domain of the extractions at band `j`: ordinary part in the chart
data's domain and evaluation point in the wide room `|Θ| < 1/2`, which contains
the extraction domain with a fixed margin in `Θ`. -/
def layerWideDomain (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : ℕ) : Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Y.ordinaryDomain ∧
    (layerPresentation X C word Y 0 0).pointAt j x ∈ layerWideRoom (B := B) Y}

end Hilbert16.OneRateLayers
