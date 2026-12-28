import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Dispersal of the layer charge description into flag packets

Along a flag substitution the primary clock splits as its leading node times
a unit with strict-small ratio arguments. The layer exponential is kept as
its exact affine flag shift, outside clock powers are explicit translations,
and the inverse clock is a strict-small shift monomial. Taylor extraction of
the small arguments at their first indices, retiring the optimal order at the
first index of the inverse leading clock, gives the terminal array. Only the
flag-independent charge coefficients enter it.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Dispersal: for every compatible certificate and flag substitution the
actual derivative jet has a packet whose terminal array is the flag
extraction of the charge coefficients, with every admissible column safe.
Bands before the leading index use the actual holomorphic output; the owning
fringe uses the charge description to a large fixed budget; later bands
Taylor-extract their first-index arguments; frozen optimal orders on
fixed-factor bins of the leading clock modulus give the cutoffs; Cauchy
estimates on exponentially small neighborhoods give independent
derivatives; all constants are common to controlled families.
Source: `07-regular.tex:433–566,568–641`. -/
theorem exists_layerExtracted_packets {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ P : PrimitivePacketConstruction A word,
      P.core.tree.array = layerExtractedArray X C A word ∧ EveryColumnSafe P :=
  (layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)).exists_construction_of_safe
    (layer_anchoredResponses X C hC A word).safe

/-- Coefficient descent: the flag extraction of the same charge coefficients
along a retested substitution is the finite Taylor extraction of the source
extraction, with the retest's insertion, ordinary map and increments. The
exact affine shifts and ratio formulas are rewritten on the refinement and
the retired optimal order does not enter a terminal coefficient.
Source: `07-regular.tex:643–679`. -/
theorem layerExtractedArray_descent {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k m' n' k' : ℕ} {F : FlagSignature m k}
    {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b}
    {D' : RealFlagCoordinates F' n' b'} {A : PrimitiveFlagMap (.layer S C) D}
    {A' : PrimitiveFlagMap (.layer S C) D'} (R : PrimitiveRetest A A') (word : List (Fin a))
    (P : PrimitivePacketConstruction A word) (P' : PrimitivePacketConstruction A' word)
    (hP : P.core.tree.array = layerExtractedArray X C A word)
    (hP' : P'.core.tree.array = layerExtractedArray X C A' word) :
    Nonempty (PrimitiveRetestDiagram R P P') :=
  ⟨{ Context := Unit
     sourceContext := ()
     targetContext := ()
     extraction := retestTaylor R.toRetestCoordinates P.core.tree.array
     insertion_identity := rfl
     ordinary_identity := rfl
     increments_identity := fun _ _ _ => rfl
     coefficient_identity := fun sign ν => by
       rw [retestTaylor_apply_germ, hP, hP', layerExtracted_retest X C hC R word sign] }⟩

end Hilbert16.OneRateLayers
