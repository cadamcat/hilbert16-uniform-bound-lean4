import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The layer trajectory is an orbit of the layer flow
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `funext i`; `Fin.addCases` on `i`; `simp only [layerFastProfile, layerFlowFast, Fin.append_left, Fin.append_right]`; then `mul_assoc`, `← Complex.exp_add` and `ring_nf` in the exponent: `-(a) * (D + τ) = -(a) * D + -(a) * τ` and `-(b) * (q - (D + τ)) = -(b) * (q - D) + b * τ`. -/
/-- Moving along the layer trajectory by fast time `τ` is the layer flow of the fast arguments for time `τ`. -/
theorem layerFastProfile_add (S : LayerSpec) (q D τ : ℂ) (w : LayerBoundedPoint S) :
    layerFastProfile S q (D + τ) w = layerFlowFast S τ (layerFastProfile S q D w) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerFastProfile, layerFlowFast, Fin.append_left]
    have harg :
        -(S.left.weight i : ℂ) * (D + τ) =
          (-(S.left.weight i : ℂ) * D) + (-(S.left.weight i : ℂ) * τ) := by
      ring
    rw [harg, Complex.exp_add]
    simp only [mul_assoc]
  · simp only [layerFastProfile, layerFlowFast, Fin.append_right]
    have harg :
        -(S.right.weight i : ℂ) * (q - (D + τ)) =
          (-(S.right.weight i : ℂ) * (q - D)) + (S.right.weight i : ℂ) * τ := by
      ring
    rw [harg, Complex.exp_add]
    simp only [mul_assoc]

end Hilbert16.OneRateLayers
