import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.StableMiddleCoefficient
import Hilbert16.OneRateLayers.Stable.Pending.StableTripleSum
import Hilbert16.OneRateLayers.Stable.ReducedDefs
import Hilbert16.OneRateLayers.Stable.ReducedTaylor
/-!
# Charge description of a stable passage from its reduced family

The coefficient of `ζ^k h^j` of the reduced endpoint family is the stable
charge coefficient; the coefficients with a positive power of the middle
variable vanish, so the description has no outside clock power.
Source: `07-regular.tex:398–429`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Taylor expansion of the reduced endpoint family of a stable passage gives its finite charge description.
Source: `07-regular.tex:398–429`. -/
theorem stableChargeDescription_of_reducedFamily {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B} (V : StableReducedFamily Φ) :
    Nonempty (StableChargeDescription Φ) := by
  refine ⟨{ coefficient := fun k j => stableReducedCoefficient V k 0 j
            analytic := fun k j => stableReducedCoefficient_analytic V k 0 j
            gevrey := fun k => ?_
            remainder := fun K => ?_ }⟩
  · obtain ⟨G, hG, hb⟩ := stableReducedCoefficient_gevrey V k
    exact ⟨G, hG, fun j w hw => hb 0 j w hw⟩
  · obtain ⟨p₀, hp₀, h⟩ := stableReducedCoefficient_remainder V K
    refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
    obtain ⟨T, sl, d, c, hd, hc, h'⟩ := h p hp hpp
    refine ⟨T, sl, d, c, hd, hc, fun q hq w hw J hJ1 hJ2 => ?_⟩
    have hb := h' q hq w hw J hJ1 hJ2
    rw [stableTripleChargeSum_eq_of_middle (c := stableReducedCoefficient V) (w := w)
      (fun k l j hl => stableReducedCoefficient_middle V hl) K J q] at hb
    exact hb

end Hilbert16.OneRateLayers
