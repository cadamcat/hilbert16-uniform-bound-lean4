import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.Dispersal
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedPackets
import Hilbert16.RawPackets.ChargeCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.LayerCohortResponses
import Hilbert16.RawPackets.StableCohortResponses
import Hilbert16.RawPackets.WeightedCohortResponses
/-! # Concrete chart-frame response sources

The layer, stable, weighted and charge chart dispersals retain their actual
raw jets, common-threshold response recipes and prescribed-tag retagging when producing packets in smaller
chart frames. The extracted array belongs to the same concrete construction.
Source: `04-calculus.tex:90–158`; `07-regular.tex:433–641`;
`08-mixed.tex:438–517,1138–1423`; `11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.OneRateLayers Hilbert16.MixedLayers

/-- The layer charge description supplies concrete common-threshold response sources for its
extracted array in every smaller chart frame.
Source: `07-regular.tex:433–641`; `04-calculus.tex:90–158`. -/
theorem layer_chartFramed_with_cohortSource {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) :
    ChartFramedWithCohortSource A word (layerExtractedArray X C A word) :=
  (layerChartDispersal X C hC A word
    (layer_chartColumnStructure X C hC A word)).chartFramed_with_cohortSource
      (layer_cohortPlannedResponses X C hC A word)
      (layerJet_raw_domain_retag X C hC A word)

/-- The stable charge description supplies concrete common-threshold response sources for its
extracted array in every smaller chart frame.
Source: `07-regular.tex:433–641`; `04-calculus.tex:90–158`. -/
theorem stable_chartFramed_with_cohortSource {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) :
    ChartFramedWithCohortSource A word (stableExtractedArray X C A word) :=
  (stableChartDispersal X C hC A word
    (stable_chartColumnStructure X C hC A word)).chartFramed_with_cohortSource
      (stable_cohortPlannedResponses X C hC A word)
      (stableJet_raw_domain_retag X C hC A word)

/-- A weighted chart supplies concrete common-threshold response sources for its actual array in
every smaller chart frame.
Source: `08-mixed.tex:1138–1423`; `04-calculus.tex:90–158`. -/
theorem weighted_chartFramed_with_cohortSource
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
    (X : MixedWeightedChart word A) : ChartFramedWithCohortSource A word X.array :=
  (X.dispersal X.array rfl).chartFramed_with_cohortSource
    (X.cohortPlannedResponses X.array rfl) (X.raw_domain_retag X.array)

/-- A charge chart supplies concrete common-threshold response sources for its actual array in
every smaller chart frame.
Source: `08-mixed.tex:438–517,1138–1423`; `04-calculus.tex:90–158`. -/
theorem charge_chartFramed_with_cohortSource
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {G : MixedTreeCoefficients S} {c₀ : ℝ}
    {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
    (X : MixedChargeChart G c₀ word A) : ChartFramedWithCohortSource A word X.array :=
  (X.dispersal X.array rfl).chartFramed_with_cohortSource
    (X.cohortPlannedResponses X.array rfl) (X.raw_domain_retag X.array)

end Hilbert16.RawPackets
