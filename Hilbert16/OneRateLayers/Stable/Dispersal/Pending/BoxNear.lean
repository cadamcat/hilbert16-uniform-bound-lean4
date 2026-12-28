import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.BoxNear
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Points near the library box

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec}

/- Proof sketch. `StableBoundedPoint S` carries the sup norm of a product, so each component difference has norm `≤ ‖w' - w‖` (`norm_fst_le`, `norm_snd_le`, iterated). Then `‖w'.1‖ ≤ ‖w.1‖ + ‖w' - w‖ < a + a/2` and likewise for the other three components (`norm_sub_le`-type triangle inequalities, `min_le_left`, `min_le_right`), with `3/2 * a = a + a/2`. -/
/-- A point within half the smallest radius of a point of the library box lies in the box with radii `3/2` times larger. -/
theorem mem_stableBoundedBox_of_near {a i p : ℝ} {w w' : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S i p) (hd : ‖w' - w‖ ≤ min a (min i p) / 2) :
    w' ∈ stableBoundedBox S (3 / 2 * i) (3 / 2 * p) := by
  simp only [stableBoundedBox] at hw ⊢
  obtain ⟨hwi, hwp⟩ := hw
  refine ⟨?_, ?_⟩
  · have h1 : ‖w'.1 - w.1‖ ≤ min a (min i p) / 2 :=
      le_trans (norm_fst_le (w' - w)) hd
    have h2 : min a (min i p) ≤ i := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : ‖w'.1‖ ≤ ‖w'.1 - w.1‖ + ‖w.1‖ := by
      simpa using norm_add_le (w'.1 - w.1) w.1
    linarith
  · have h1 : ‖w'.2 - w.2‖ ≤ min a (min i p) / 2 :=
      le_trans (norm_snd_le (w' - w)) hd
    have h2 : min a (min i p) ≤ p := le_trans (min_le_right _ _) (min_le_right _ _)
    have h3 : ‖w'.2 - complexify S.parameterCenter‖ ≤
        ‖w'.2 - w.2‖ + ‖w.2 - complexify S.parameterCenter‖ := by
      have h := norm_add_le (w'.2 - w.2) (w.2 - complexify S.parameterCenter)
      rwa [show w'.2 - w.2 + (w.2 - complexify S.parameterCenter) =
        w'.2 - complexify S.parameterCenter by abel] at h
    linarith

end Hilbert16.OneRateLayers
