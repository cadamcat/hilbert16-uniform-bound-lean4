import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The optimal-order proportion is positive

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. `stableProportion` is a `min` of the largest admissible proportion `(X.remainder κ).choose` (positive: `(X.remainder κ).choose_spec.1`) and `1 / (8 G)` with `G > 0` (`(exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1`); `lt_min`, `positivity`. The second part is `min_le_right`. -/
/-- The proportion of the optimal inverse-clock order is positive and small against the enlarged Gevrey constant. -/
theorem stableProportion_pos (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    (κ : ℕ) : 0 < stableProportion X C word κ ∧
      8 * stableProportion X C word κ * (exists_stableJetCoefficient_gevrey_wide X C word κ).choose ≤ 1 := by
  unfold stableProportion
  set G := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose
  have hG : 0 < G := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  constructor
  · exact lt_min (X.remainder κ).choose_spec.1 (by positivity)
  · calc
      8 * min (X.remainder κ).choose (1 / (8 * G)) * G =
          min (X.remainder κ).choose (1 / (8 * G)) * (8 * G) := by ring
      _ ≤ (1 / (8 * G)) * (8 * G) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := by field_simp

end Hilbert16.OneRateLayers
