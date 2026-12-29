import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # Fixed ordinary rooms of concrete dispersals

The fixed geometric part of each original plan is retained before the
finite request and its terminal coefficient components are chosen.
Source: `07-regular.tex:433–509`; `08-mixed.tex:1239–1246`;
`06-additive.tex:1209–1748`.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.OneRateLayers Hilbert16.MixedLayers

/-- The literal fixed room used by a concrete dispersal's plans. Primitive
identification preserves the original room together with the whole plan. -/
inductive ConcreteChartDispersalFixedRoom
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} :
    {K : ScalarKernel a} → {model : PrimitiveCertificate K} → {A : PrimitiveFlagMap model D} →
    {word : List (Fin a)} → {array : PairedArray m n b} →
    {E : FlagChartExtension D} → ChartDispersal A word array E → Set (ComplexSpace n) → Prop where
  | layer {K : ScalarKernel a} {S : LayerSpec} {R : LayerRectification S}
      {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
      (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
      (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
      ConcreteChartDispersalFixedRoom (layerChartDispersal X C hC A word
        (layer_chartColumnStructure X C hC A word))
        (layerBoxRoom B (layerChartData A) ∩ (layerChartExtension A).innerRoom)
  | stable {K : ScalarKernel a} {S : StableSpec} {N : StableFormalNormalization S}
      {B : StableLibrarySize N} {Φ : StableComplexPassage B}
      (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
      (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
      ConcreteChartDispersalFixedRoom (stableChartDispersal X C hC A word
        (stable_chartColumnStructure X C hC A word))
        (stableBoxRoom B (stableChartData A) ∩ (stableChartExtension A).innerRoom)
  | weighted {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
      {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
      (X : MixedWeightedChart word A) :
      ConcreteChartDispersalFixedRoom (X.dispersal X.array rfl) (X.boxRoom ∩ X.innerBox)
  | charge {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
      {G : MixedTreeCoefficients S} {c₀ : ℝ}
      {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
      (X : MixedChargeChart G c₀ word A) :
      ConcreteChartDispersalFixedRoom (X.dispersal X.array rfl) (X.boxRoom ∩ X.innerBox)
  | additive {K : ScalarKernel a} {model : PrimitiveCertificate K}
      (hmodel : AdditiveA.IsAdditiveModel model)
      (X : AdditiveA.AdditiveChargeData K model) (A : PrimitiveFlagMap model D)
      (word : List (Fin a)) :
      ConcreteChartDispersalFixedRoom (canonicalAdditiveChartDispersal hmodel X A word)
        (AdditiveA.additiveBoxRoom X (AdditiveA.additiveChartData A) ∩
          Metric.ball (complexify b) (AdditiveA.additiveOrdRadius X A))
  | primitiveIdentification {K0 K1 : ScalarKernel a}
      {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
      {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
      {array : PairedArray m n b} {E : FlagChartExtension D}
      (X : ChartDispersal A0 word0 array E) {O : Set (ComplexSpace n)}
      (fixed : ConcreteChartDispersalFixedRoom X O)
      (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
      (agreement : PrimitiveJetAgreement A0 word0 A1 word1) :
      ConcreteChartDispersalFixedRoom (X.reidentifyPrimitive A1 word1 agreement) O

end Hilbert16.RawPackets
