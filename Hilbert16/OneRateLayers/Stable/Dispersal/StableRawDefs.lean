import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Definitions for the raw atlas of a stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

The complex clock of a flag map is its primary combination of complex flag
scales plus the holomorphic extension of its ordinary remainder; the complex
bounded arguments are the holomorphic extensions of the bounded arguments,
read through the complexified layout. On the passage domain the central
function is the complex jet of the passage output along the ambient word.
Terminal labels carry holomorphic representatives of their coefficient germs,
absent children are zero.

Source: `07-regular.tex:62–136,433–509`; `04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a}

/-- The complexified clock and bounded components of an ambient direction. -/
def stableDirection (v : StableArguments S.ordinaryDimension) :
    ℂ × StableBoundedPoint S :=
  ((v.1 : ℂ), stableBoundedDirection v)

/-- The complexified layout of a complex ambient argument. -/
def stableComplexLayout (C : StableCertificate K S) (y : ComplexSpace a) : ℂ × StableBoundedPoint S :=
  ∑ j, y j • stableDirection (C.layout (Pi.single j 1))

/-- The complex jet of the passage output along an ambient word, in the
complexified layout directions (outermost letter last applied). -/
def stableComplexJet (Φ : StableComplexPassage B) (C : StableCertificate K S) :
    List (Fin a) → ℂ × StableBoundedPoint S → ℂ
  | [] => Function.uncurry Φ.output
  | j :: rest => fun p =>
      fderiv ℂ (stableComplexJet Φ C rest) p (stableDirection (C.layout (Pi.single j 1)))

/-- The holomorphic ordinary data of a stable flag map: its clock remainder and
its bounded arguments, extended near the closed ordinary ball. -/
structure StableChartData {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D)
    (E : FlagChartExtension D) where
  clock : FlagOrdinaryExtension E (clockOrdinaryPart (A.clockExpression 0))
  bounded : ∀ j : Fin a, FlagOrdinaryExtension E (fun t => A.boundedArguments t j)

namespace StableChartData

variable {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

/-- The common complex ordinary domain of the chart data. -/
def ordinaryDomain (Y : StableChartData A E) : Set (ComplexSpace n) :=
  E.domain ∩ Y.clock.domain ∩ ⋂ j, (Y.bounded j).domain

/-- The complex passage point of a complex independent point. -/
def point (Y : StableChartData A E) (x : ComplexSpace (n + k)) : ℂ × StableBoundedPoint S :=
  (flagComplexClock E (A.clockExpression 0) Y.clock x,
    (stableComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2)

end StableChartData

/-- The domain of the continued passage. -/
def stablePassageDomain (Φ : StableComplexPassage B) : Set (ℂ × StableBoundedPoint S) :=
  clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
    stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)

/-- The passage points of the central labels: the clock sector times the `3/2` box, which lies with positive
distance inside the passage domain, where the jets of the continued passage are bounded
(`StableComplexPassage.exists_jet_bound`). Source: `04-calculus.tex:46–53` (the request's box lies with positive
distance in the labels' argument domains). -/
def stableCentralPassageDomain (Φ : StableComplexPassage B) : Set (ℂ × StableBoundedPoint S) :=
  clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
    stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)

theorem stableCentralPassageDomain_subset (Φ : StableComplexPassage B) :
    stableCentralPassageDomain Φ ⊆ stablePassageDomain Φ := by
  rintro p ⟨hs, h1, h2⟩
  exact ⟨hs, by linarith [B.input_positive], by linarith [B.parameter_positive]⟩

/-- The domain of the central function: ordinary part in the data's domain and
passage point in the central passage domain. -/
def stableCentralDomain (Φ : StableComplexPassage B) {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E) :
    Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Y.ordinaryDomain ∧ Y.point x ∈ stableCentralPassageDomain Φ}

end Hilbert16.OneRateLayers
