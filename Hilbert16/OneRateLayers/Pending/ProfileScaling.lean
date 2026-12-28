import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The layer trajectory as weighted scaling
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `funext i`, `Fin.addCases`, `Fin.append_left/right`; `Complex.exp (-(a : ℂ) * D) = Complex.exp (-D) ^ a` by `← Complex.exp_nat_mul` and `ring_nf`; similarly with `q - D`. -/
/-- The layer trajectory at fast time `D` scales the left amplitudes by powers of `exp (-D)` and the right amplitudes by powers of `exp (-(q - D))`. -/
theorem layerFastProfile_eq_scaled (S : LayerSpec) (q D : ℂ) (w : LayerBoundedPoint S) :
    layerFastProfile S q D w = Fin.append (fun i => w.1 i * Complex.exp (-D) ^ S.left.weight i)
      (fun i => w.2.1 i * Complex.exp (-(q - D)) ^ S.right.weight i) := by
  unfold layerFastProfile
  congr 1
  · ext i
    rw [show -(S.left.weight i : ℂ) * D = (S.left.weight i : ℂ) * (-D) by ring,
      Complex.exp_nat_mul]
  · ext i
    rw [show -(S.right.weight i : ℂ) * (q - D) = (S.right.weight i : ℂ) * (-(q - D)) by ring,
      Complex.exp_nat_mul]

end Hilbert16.OneRateLayers
