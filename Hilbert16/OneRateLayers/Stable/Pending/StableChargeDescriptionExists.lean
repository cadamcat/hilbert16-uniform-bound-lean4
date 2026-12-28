import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.ChargeDescription
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.StableReducedFamilyExists
import Hilbert16.OneRateLayers.Stable.ReducedDefs
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The stable passage has a finite charge description with Gevrey-1 flag-independent coefficients and no outside clock
power: the Taylor coefficients of its reduced endpoint family. Source: `07-regular.tex:138–183,305–332,398–429`. -/
theorem exists_stableChargeDescription {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} (Φ : StableComplexPassage B) : Nonempty (StableChargeDescription Φ) :=
  let ⟨V⟩ := exists_stableReducedFamily Φ
  stableChargeDescription_of_reducedFamily V

end Hilbert16.OneRateLayers
