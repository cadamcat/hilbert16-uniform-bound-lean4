import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CollarTopology
/-!
# Pointwise regularity of the original inner seam cutoffs

Each original inner collar is open. Its supplied smooth cutoff is therefore
continuously differentiable at every point of that same collar.
Source: 03-separation.tex:270–294,321–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Inner cutoff regularity on its actual collar. -/
theorem seamCutoff_contDiffAt (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) (χ : SeamCutoff (geometry.room sign j).collar)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) : ContDiffAt ℝ 1 χ.value z :=
  (χ.smooth.contDiffAt ((inner_collar_isOpen geometry sign j hj).mem_nhds hz)).of_le
    (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
