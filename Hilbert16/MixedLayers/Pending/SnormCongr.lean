import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Norms see only the index set
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `tsum_congr`; for `⇑d ∈ T` the coefficients agree by `h ⇑d` (`cf`, `Finsupp.equivFunOnFinite_symm_coe`), otherwise both indicators vanish. -/
/-- Series with equal coefficients on the index set have equal norms. -/
theorem snorm_congr {T : Set (Fin n → ℕ)} {w : ℝ≥0} {s t : FastSeries n} (h : ∀ μ ∈ T, cf s μ = cf t μ) :
    snorm T w s = snorm T w t := by
  unfold snorm
  apply tsum_congr
  intro d
  by_cases hd : ⇑d ∈ T
  · have hmem : d ∈ {e : Fin n →₀ ℕ | ⇑e ∈ T} := hd
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    have hcoeff : MvPowerSeries.coeff d s = MvPowerSeries.coeff d t := by
      simpa [cf] using h (⇑d) hd
    rw [hcoeff]
  · have hnot : d ∉ {e : Fin n →₀ ℕ | ⇑e ∈ T} := hd
    simp only [Set.indicator_of_notMem hnot]

end Hilbert16.MixedLayers
