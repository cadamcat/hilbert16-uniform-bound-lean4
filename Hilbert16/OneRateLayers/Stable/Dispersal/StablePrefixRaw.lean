import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The prefix functions of the stable dispersal

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

Up to the leading band `i` of the primary clock the raw functions are the
actual holomorphic output. After it, the label of prefix `α` is the weighted
first-index extraction of the charge part fixed by the leading entry of `α`:
the endpoint damping is kept as its exact affine shift, outside clock powers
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
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The prefix functions of chart data are smooth on their domains after the leading band. The atlas's chart data
have this property (`stablePrefixSmooth_chartData`, `StablePrefixSmooth.lean`: the late bands by finiteness of
the inverse-clock sum, the weighted bands through the bidisk estimates). Source: `07-regular.tex:459–526`. -/
def StablePrefixSmooth (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ m) (α : Space j), (stableLeadNode A).val < j →
    ContDiffOn ℝ ⊤ (stablePrefixValue X C word Y j hj α) (stablePrefixDomain X C word Y j)

/-- The dispersal's raw function at a prefix label that is neither the root,
an absent child nor a terminal label. In bands up to the leading index `i` of
the primary clock it is the actual holomorphic output; after it, the weighted
first-index extraction of the charge part of the label
(`07-regular.tex:449–497`). Both lateral signs use the same formulas. -/
def stablePrefixRaw (X : StableChargeDescription Φ) (C : StableCertificate K S) (_hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (E : FlagChartExtension D)
    (Y : StableChartData A E) (hsm : StablePrefixSmooth X C word Y) (_sign : Bool) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) :=
  if h : α.1.val ≤ (stableLeadNode A).val then stableCentral Φ Y word
  else
  { Representative := FlagLift F
    tag := id
    domain := fun _ => stablePrefixDomain X C word Y α.1.val
    domain_open := fun _ => isOpen_stablePrefixDomain X C word Y α.1.val
    value := fun _ => stablePrefixValue X C word Y α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
    smooth := fun _ => (hsm α.1.val _ α.2 (by omega)).of_le le_top
    overlap := fun _ _ _ _ _ => rfl }

end Hilbert16.OneRateLayers
