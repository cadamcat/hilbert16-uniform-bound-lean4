import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedFamily
import Hilbert16.OneRateLayers.ReducedTaylor
/-!
# Finite charge description of a layer passage
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The finite charge description of the continued passage: imbalance
normalization modulo high mixed charge, optimal truncation with exponentially
small residual, the mixed-monomial charge bound on the polygon, inversion of
the input transform, the positive-charge drift, comparison with the actual
solution, and the Taylor expansion of the endpoint operations in the layer
exponential with at most `k` nested drift integrals at charge `k`.
Source: `07-regular.tex:138–183,305–429`. -/
theorem exists_layerChargeDescription {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} (Φ : LayerComplexPassage B) :
    Nonempty (LayerChargeDescription Φ) :=
  let ⟨V⟩ := exists_layerReducedFamily Φ
  layerChargeDescription_of_reducedFamily V

end Hilbert16.OneRateLayers
