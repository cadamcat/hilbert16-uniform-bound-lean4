import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.FiberCompositionCongr
/-!
# Truncating the fibers above the fiber order
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedFiberComposition_congr` (`Hilbert16.MixedLayers.Pending.FiberCompositionCongr`) with `F' = F`, `φ' = φ`:
for `1 ≤ k ≤ m ≤ M` the truncated fiber `if k ≤ M then t k ν else 0` is `t k ν` (`if_pos (hk.trans hm)`). -/
/-- A fiber composition at fiber order `m ≤ M` does not see the fibers above `M`. -/
theorem mixedFiberComposition_trunc (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) {m M : ℕ} (hm : m ≤ M) (μ : MixedFastIndex S) :
    mixedFiberComposition S F φ (fun k ν => if k ≤ M then t k ν else 0) m μ = mixedFiberComposition S F φ t m μ := by
  apply mixedFiberComposition_congr S
  · intro _ _ _
    rfl
  · intro _ _
    rfl
  · intro k _ hkm ν _
    simp [hkm.trans hm]

end Hilbert16.MixedLayers
