import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
/-!
# The optimal-order proportion is positive
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. `layerProportion` is a `min` of the largest admissible proportion `(X.remainder κ).choose` (positive: `(X.remainder κ).choose_spec.1`) and `1 / (8 G)` with `G > 0` (`(exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1`); `lt_min`, `positivity`. The second part is `min_le_right`. -/
/-- The proportion of the optimal inverse-clock order is positive and small against the enlarged Gevrey constant. -/
theorem layerProportion_pos (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    (κ : ℕ) : 0 < layerProportion X C word κ ∧
      8 * layerProportion X C word κ * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose ≤ 1 := by
  have hp : 0 < (X.remainder κ).choose := (X.remainder κ).choose_spec.1
  have hG : 0 < (exists_layerJetCoefficient_gevrey_wide X C word κ).choose :=
    (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hq : 0 < 1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose) := by
    positivity
  refine ⟨?_, ?_⟩
  · rw [layerProportion]
    exact lt_min hp hq
  · rw [layerProportion]
    have hle : min (X.remainder κ).choose
          (1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose)) ≤
        1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose) := min_le_right _ _
    calc
      8 * min (X.remainder κ).choose
            (1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose)) *
          (exists_layerJetCoefficient_gevrey_wide X C word κ).choose
          = min (X.remainder κ).choose
              (1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose)) *
            (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose) := by ring
      _ ≤ (1 / (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose)) *
            (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose) := by
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 := by
          rw [div_mul_cancel₀ _ (by positivity : (8 * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose) ≠ 0)]

end Hilbert16.OneRateLayers
