import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedRetest
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Coefficient descent of the stable extraction

Along a retested substitution the flag extraction of the same stable charge
coefficients is the finite Taylor extraction of the source extraction.
Source: `07-regular.tex:643–679`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Coefficient descent: the retest diagram of two packets whose terminal arrays are the stable flag extractions.
Source: `07-regular.tex:643–679`. -/
theorem stableExtractedArray_descent {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k m' n' k' : ℕ} {F : FlagSignature m k}
    {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b}
    {D' : RealFlagCoordinates F' n' b'} {A : PrimitiveFlagMap (.stable S C) D}
    {A' : PrimitiveFlagMap (.stable S C) D'} (R : PrimitiveRetest A A') (word : List (Fin a))
    (P : PrimitivePacketConstruction A word) (P' : PrimitivePacketConstruction A' word)
    (hP : P.core.tree.array = stableExtractedArray X C A word)
    (hP' : P'.core.tree.array = stableExtractedArray X C A' word) :
    Nonempty (PrimitiveRetestDiagram R P P') :=
  ⟨{ Context := Unit
     sourceContext := ()
     targetContext := ()
     extraction := retestTaylor R.toRetestCoordinates P.core.tree.array
     insertion_identity := rfl
     ordinary_identity := rfl
     increments_identity := fun _ _ _ => rfl
     coefficient_identity := fun sign ν => by
       rw [retestTaylor_apply_germ, hP, hP', stableExtracted_retest X C hC R word sign] }⟩

end Hilbert16.OneRateLayers
