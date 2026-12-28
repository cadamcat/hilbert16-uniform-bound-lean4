import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Endpoint layers of the layer trajectory
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Both by `funext i`, `Fin.addCases`, `simp [layerFastProfile, layerEndpointRight, layerEndpointLeft, Fin.append_left, Fin.append_right]`. At `D = 0`: left factor `Complex.exp (-(a) * 0) = 1`; right factor `Complex.exp (-(b) * (q - 0)) = Complex.exp (-q) ^ b` by `← Complex.exp_nat_mul` and `ring_nf`. At `D = q`: right factor `Complex.exp (-(b) * (q - q)) = 1` (`sub_self`), left factor `Complex.exp (-(a) * q) = Complex.exp (-q) ^ a`. -/
/-- At fast time zero the trajectory has the left amplitudes and the right amplitudes times powers of the layer exponential; at fast time `q`, the reverse. -/
theorem layerFastProfile_endpoints (S : LayerSpec) (q : ℂ) (w : LayerBoundedPoint S) :
    layerFastProfile S q 0 w = layerEndpointRight S w (Complex.exp (-q)) ∧
      layerFastProfile S q q w = layerEndpointLeft S w (Complex.exp (-q)) := by
  constructor
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [layerFastProfile, layerEndpointRight]
    · simp only [layerFastProfile, layerEndpointRight, Fin.append_left,
        Fin.append_right, sub_zero]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [layerFastProfile, layerEndpointLeft, Fin.append_left,
        Fin.append_right]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    · simp [layerFastProfile, layerEndpointLeft]

end Hilbert16.OneRateLayers
