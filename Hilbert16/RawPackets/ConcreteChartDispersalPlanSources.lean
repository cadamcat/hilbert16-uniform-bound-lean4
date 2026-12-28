import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
/-! # Concrete origins of chart-frame plans

The original layer, stable, weighted, charge or canonical additive construction is retained
before choosing a smaller chart and free room. Its actual restricted plan
and full response source belong to the same selected packet.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`;
`06-additive.tex:1209–1748`; `07-regular.tex:433–641`; `08-mixed.tex:438–517,1138–1423`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.OneRateLayers Hilbert16.MixedLayers

/-- The literal dispersal constructions and their retained primitive
identifications, indexed by their kernels and entire results. The original
construction data remain available when comparing plans. Each certificate lies
in the input room of its library, which a refined flag asks anew.
Source: `04-calculus.tex:1107–1144`, `07-regular.tex:433–641`, `08-mixed.tex:1366–1491`. -/
inductive ConcreteChartDispersalOrigin
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} :
    {K : ScalarKernel a} → {model : PrimitiveCertificate K} → {A : PrimitiveFlagMap model D} →
    {word : List (Fin a)} → {array : PairedArray m n b} →
    {E : FlagChartExtension D} → ChartDispersal A word array E → Prop where
  | layer {K : ScalarKernel a} {S : LayerSpec} {R : LayerRectification S}
      {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
      (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
      (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
      ConcreteChartDispersalOrigin (layerChartDispersal X C hC A word
        (layer_chartColumnStructure X C hC A word))
  | stable {K : ScalarKernel a} {S : StableSpec} {N : StableFormalNormalization S}
      {B : StableLibrarySize N} {Φ : StableComplexPassage B}
      (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
      (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
      ConcreteChartDispersalOrigin (stableChartDispersal X C hC A word
        (stable_chartColumnStructure X C hC A word))
  | weighted {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
      {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
      (X : MixedWeightedChart word A) (compatible : MixedWeightedCompatible A) (sweeps : X.ColumnSweeps) :
      ConcreteChartDispersalOrigin (X.dispersal X.array rfl)
  | charge {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
      {G : MixedTreeCoefficients S} {c₀ : ℝ}
      {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
      (X : MixedChargeChart G c₀ word A) (compatible : (mixedTreeSize G).Compatible C) :
      ConcreteChartDispersalOrigin (X.dispersal X.array rfl)
  | additive {K : ScalarKernel a} {model : PrimitiveCertificate K} (hmodel : AdditiveA.IsAdditiveModel model)
      (X : AdditiveA.AdditiveChargeData K model) (A : PrimitiveFlagMap model D)
      (word : List (Fin a)) :
      ConcreteChartDispersalOrigin (canonicalAdditiveChartDispersal hmodel X A word)

  | primitiveIdentification {K0 K1 : ScalarKernel a}
      {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
      {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
      {array : PairedArray m n b} {E : FlagChartExtension D}
      (X : ChartDispersal A0 word0 array E) (origin : ConcreteChartDispersalOrigin X)
      (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
      (agreement : PrimitiveJetAgreement A0 word0 A1 word1) :
      ConcreteChartDispersalOrigin (X.reidentifyPrimitive A1 word1 agreement)

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {D : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}

/-- One fixed concrete construction supplies all its smaller chart packets,
with the original dispersal, actual shrink and whole plan retained. -/
def ChartFramedWithConcretePlanSource (A : PrimitiveFlagMap model D)
    (word : List (Fin a)) (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : FlagChartExtension D) (X : ChartDispersal A word array E₀),
    ConcreteChartDispersalOrigin X ∧ ChartFramedWithCohortPlanTrace X

/-- Project the full original source from the same selected packet and its
plan trace, without making a second packet choice. -/
theorem ChartFramedWithConcretePlanSource.cohortSource
    (h : ChartFramedWithConcretePlanSource A word array) :
    ChartFramedWithCohortSource A word array := by
  obtain ⟨E₀, X, _, htrace⟩ := h
  refine ⟨E₀, X.freeDomain, X.freeDomain_open, X.reference_free,
    fun E hE V hopen hV href => ?_⟩
  obtain ⟨Q, harray, htransitions, hlabels, huses, ⟨trace⟩⟩ :=
    htrace E hE V hopen hV href
  exact ⟨Q, harray, htransitions, hlabels, huses, trace.source⟩

/-- Retain the same original concrete construction and whole plan traces
under an identity of the represented primitive on the coordinate domain.
The selected array is unchanged.
Source: `04-calculus.tex:95–122`; `10-terminal.tex:1031–1043`. -/
theorem ChartFramedWithConcretePlanSource.reidentifyPrimitive
    {K1 : ScalarKernel a} {model1 : PrimitiveCertificate K1}
    (source : ChartFramedWithConcretePlanSource A word array)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (agreement : PrimitiveJetAgreement A word A1 word1) :
    ChartFramedWithConcretePlanSource A1 word1 array := by
  obtain ⟨E₀, X, origin, trace⟩ := source
  exact ⟨E₀, X.reidentifyPrimitive A1 word1 agreement,
    .primitiveIdentification X origin A1 word1 agreement,
    X.reidentifyPrimitive_cohortPlanTrace A1 word1 agreement trace⟩

/-- The actual layer construction retains its origin and all restricted
plan traces before the chart and free room are chosen. -/
theorem layer_chartFramed_with_concretePlanSource {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) :
    ChartFramedWithConcretePlanSource A word (layerExtractedArray X C A word) :=
  ⟨_, layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word),
    .layer X C hC A word, layer_chartFramed_with_cohortPlanTrace X C hC A word⟩

/-- The actual stable construction retains its origin and all restricted
plan traces before the chart and free room are chosen. -/
theorem stable_chartFramed_with_concretePlanSource {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) :
    ChartFramedWithConcretePlanSource A word (stableExtractedArray X C A word) :=
  ⟨_, stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word),
    .stable X C hC A word, stable_chartFramed_with_cohortPlanTrace X C hC A word⟩

/-- The actual weighted construction keeps its order-two plan and the full
weighted chart data on all the resulting selected packets. -/
theorem weighted_chartFramed_with_concretePlanSource
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
    (X : MixedWeightedChart word A) (compatible : MixedWeightedCompatible A) (sweeps : X.ColumnSweeps) :
    ChartFramedWithConcretePlanSource A word X.array :=
  ⟨_, X.dispersal X.array rfl, .weighted X compatible sweeps, weighted_chartFramed_with_cohortPlanTrace X⟩

/-- The actual charge construction keeps its coefficients and charge chart
data on all the resulting selected packets. -/
theorem charge_chartFramed_with_concretePlanSource
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {G : MixedTreeCoefficients S} {c₀ : ℝ}
    {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
    (X : MixedChargeChart G c₀ word A) (compatible : (mixedTreeSize G).Compatible C) :
    ChartFramedWithConcretePlanSource A word X.array :=
  ⟨_, X.dispersal X.array rfl, .charge X compatible, charge_chartFramed_with_cohortPlanTrace X⟩


/-- The canonical additive construction fixes its prefix before its growth
bound and retains the same full plan on every smaller chart packet. -/
theorem canonicalAdditive_chartFramed_with_concretePlanSource
    (hmodel : AdditiveA.IsAdditiveModel model) (X : AdditiveA.AdditiveChargeData K model)
    (A : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ChartFramedWithConcretePlanSource A word (AdditiveA.additiveATerminalArray X.terminal A word) :=
  ⟨_, canonicalAdditiveChartDispersal hmodel X A word, .additive hmodel X A word,
    canonicalAdditive_chartFramed_with_cohortPlanTrace hmodel X A word⟩

end Hilbert16.RawPackets
