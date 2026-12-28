import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint

/-- Project any finite coordinate tuple to its prescribed retained slots. -/
def ordinaryCoordinateProjection {n N : ℕ} (p : Fin n → Fin N) :
    Space N →L[ℝ] Space n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (p i))

@[simp] theorem ordinaryCoordinateProjection_apply {n N : ℕ} (p : Fin n → Fin N)
    (t : Space N) (i : Fin n) : ordinaryCoordinateProjection p t i = t (p i) := rfl


end Hilbert16.PackageProofs.OrdinaryPromotion
