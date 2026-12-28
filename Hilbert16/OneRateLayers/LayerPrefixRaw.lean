import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.PrefixDomainOpen
/-!
# The prefix functions of the layer dispersal

Up to the leading band `i` of the primary clock the raw functions are the
actual holomorphic output. After it, the label of prefix `α` is the weighted
first-index extraction of the charge part fixed by the leading entry of `α`:
the layer exponential is kept as its exact affine shift, outside clock powers
are shift translations, and the inverse-clock series is evaluated to the
interpolated optimal order up to the first index of `h₀` and to fixed degrees
from there on.

Source: `07-regular.tex:449–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The prefix functions of chart data are smooth on their domains after the leading band. The atlas's chart data
have this property (`layerPrefixSmooth_chartData`, `LayerPrefixSmooth.lean`: the late bands by finiteness of
the inverse-clock sum, the weighted bands through the bidisk estimates). Source: `07-regular.tex:459–526`. -/
def LayerPrefixSmooth (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D} (Y : LayerChartData A E) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ m) (α : Space j), (layerLeadNode A).val < j →
    ContDiffOn ℝ ⊤ (layerPrefixValue X C word Y j hj α) (layerPrefixDomain X C word Y j)

/-- The dispersal's raw function at a prefix label that is neither the root,
an absent child nor a terminal label. In bands up to the leading index `i` of
the primary clock it is the actual holomorphic output; after it, the weighted
first-index extraction of the charge part of the label
(`07-regular.tex:449–497`). Both lateral signs use the same formulas. -/
def layerPrefixRaw (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (_hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (E : FlagChartExtension D)
    (Y : LayerChartData A E) (hsm : LayerPrefixSmooth X C word Y) (_sign : Bool) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) :=
  if h : α.1.val ≤ (layerLeadNode A).val then layerCentral Φ Y word
  else
  { Representative := FlagLift F
    tag := id
    domain := fun _ => layerPrefixDomain X C word Y α.1.val
    domain_open := fun _ => isOpen_layerPrefixDomain X C word Y α.1.val
    value := fun _ => layerPrefixValue X C word Y α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
    smooth := fun _ => (hsm α.1.val _ α.2 (by omega)).of_le le_top
    overlap := fun _ _ _ _ _ => rfl }

end Hilbert16.OneRateLayers
