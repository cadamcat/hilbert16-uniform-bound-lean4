import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
/-! # The original free logarithm on a one-scale source band -/

namespace Hilbert16.Blueprint

/-- On an actual one-scale root band the free logarithm is the original
entire exponential. Its real values are fixed by the smallest-node clock;
angular root-ray coverage connects each band point to that real ray.
Source: 02-flags.tex:288–364; 03-separation.tex:78–112. -/
def OneScalePathIdentityStatement : Prop :=
  ∀ (P : FreePath singleFreeSignature) (G : AngularGeometry P) (sign : Bool) (z : ℂ),
    z ∈ (G.room sign 0).domain → P.freeLog z 0 = Complex.exp z

end Hilbert16.Blueprint
