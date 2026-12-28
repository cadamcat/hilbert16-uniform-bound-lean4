import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
/-!
# Ordinary preimages are open
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {n k : ℕ}

/- Proof sketch. `hU.preimage` of the continuous projection `complexOrdinaryPart` (`continuous_pi fun j => continuous_apply _`). -/
/-- The complex points whose ordinary part lies in an open set form an open set. -/
theorem isOpen_complexOrdinaryPreimage {U : Set (ComplexSpace n)} (hU : IsOpen U) :
    IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ U} := by
  exact hU.preimage (continuous_pi fun j => continuous_apply (Fin.castAdd k j))

end Hilbert16.OneRateLayers
