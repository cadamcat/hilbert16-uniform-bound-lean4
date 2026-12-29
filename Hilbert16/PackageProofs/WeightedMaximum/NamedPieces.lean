import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
/-!
The strict named interiors and collars cover the coupled domain away from
finitely many boundary heights. Vertical continuity transfers inequalities
across those heights without regularity assumptions on real-coordinate
error moduli. This is used in the proxy branch estimates of §3, lines 321–433.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- The same open collar lies in the next original band, including
both lateral determinations. -/
theorem next_band_of_collar {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain := by
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hnext : 0 < next.val := by dsimp [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  apply geometry.entering_overlap sign next hnext
  simpa only [hprev] using hz

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end Hilbert16.PackageProofs.WeightedMaximum
