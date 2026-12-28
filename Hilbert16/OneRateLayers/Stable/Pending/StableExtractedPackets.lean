import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Assembly: the stable chart dispersal (`Stable/Dispersal/StableDispersal.lean`, the stable case with
`ℓ = 0` of the layer chart dispersal) with every admissible column safe by its anchored responses, as
`exists_layerExtracted_packets` (`OneRateLayers/Dispersal.lean`). -/
/-- Dispersal of the stable charge description: for every compatible certificate and flag substitution the actual
derivative jet has a packet whose terminal array is the flag extraction of the charge coefficients, with every
admissible column safe. Source: `07-regular.tex:433–566,568–641`. -/
theorem exists_stableExtracted_packets {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∃ P : PrimitivePacketConstruction A word,
      P.core.tree.array = stableExtractedArray X C A word ∧ EveryColumnSafe P :=
  (stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)).exists_construction_of_safe
    (stable_anchoredResponses X C hC A word).safe

end Hilbert16.OneRateLayers
