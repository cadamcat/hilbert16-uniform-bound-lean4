import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Points near the library box
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec}


/- Proof sketch. `LayerBoundedPoint S` carries the sup norm of a product, so each component difference has norm `≤ ‖w' - w‖` (`norm_fst_le`, `norm_snd_le`, iterated). Then `‖w'.1‖ ≤ ‖w.1‖ + ‖w' - w‖ < a + a/2` and likewise for the other three components (`norm_sub_le`-type triangle inequalities, `min_le_left`, `min_le_right`), with `3/2 * a = a + a/2`. -/
/-- A point within half the smallest radius of a point of the library box lies in the box with radii `3/2` times larger. -/
theorem mem_layerBoundedBox_of_near {a i p : ℝ} {w w' : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S a i p) (hd : ‖w' - w‖ ≤ min a (min i p) / 2) :
    w' ∈ layerBoundedBox S (3 / 2 * a) (3 / 2 * i) (3 / 2 * p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hA : ‖w'.1 - w.1‖ ≤ min a (min i p) / 2 := by
    calc ‖w'.1 - w.1‖ = ‖(w' - w).1‖ := by simp
      _ ≤ ‖w' - w‖ := norm_fst_le _
      _ ≤ min a (min i p) / 2 := hd
  have hB : ‖w'.2.1 - w.2.1‖ ≤ min a (min i p) / 2 := by
    calc ‖w'.2.1 - w.2.1‖ = ‖(w' - w).2.1‖ := by simp
      _ ≤ ‖(w' - w).2‖ := norm_fst_le _
      _ ≤ ‖w' - w‖ := norm_snd_le _
      _ ≤ min a (min i p) / 2 := hd
  have hC : ‖w'.2.2.1 - w.2.2.1‖ ≤ min a (min i p) / 2 := by
    calc ‖w'.2.2.1 - w.2.2.1‖ = ‖(w' - w).2.2.1‖ := by simp
      _ ≤ ‖(w' - w).2.2‖ := norm_fst_le _
      _ ≤ ‖(w' - w).2‖ := norm_snd_le _
      _ ≤ ‖w' - w‖ := norm_snd_le _
      _ ≤ min a (min i p) / 2 := hd
  have hD : ‖w'.2.2.2 - w.2.2.2‖ ≤ min a (min i p) / 2 := by
    calc ‖w'.2.2.2 - w.2.2.2‖ = ‖(w' - w).2.2.2‖ := by simp
      _ ≤ ‖(w' - w).2.2‖ := norm_snd_le _
      _ ≤ ‖(w' - w).2‖ := norm_snd_le _
      _ ≤ ‖w' - w‖ := norm_snd_le _
      _ ≤ min a (min i p) / 2 := hd
  have ha : min a (min i p) / 2 ≤ a / 2 := by
    have h := min_le_left a (min i p)
    linarith
  have hi : min a (min i p) / 2 ≤ i / 2 := by
    have h := min_le_right a (min i p)
    have h' := min_le_left i p
    linarith
  have hp : min a (min i p) / 2 ≤ p / 2 := by
    have h := min_le_right a (min i p)
    have h' := min_le_right i p
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htri : ‖w'.1‖ ≤ ‖w.1‖ + ‖w'.1 - w.1‖ := by
      have h : w.1 + (w'.1 - w.1) = w'.1 := by abel
      calc ‖w'.1‖ = ‖w.1 + (w'.1 - w.1)‖ := by rw [h]
        _ ≤ ‖w.1‖ + ‖w'.1 - w.1‖ := norm_add_le _ _
    linarith
  · have htri : ‖w'.2.1‖ ≤ ‖w.2.1‖ + ‖w'.2.1 - w.2.1‖ := by
      have h : w.2.1 + (w'.2.1 - w.2.1) = w'.2.1 := by abel
      calc ‖w'.2.1‖ = ‖w.2.1 + (w'.2.1 - w.2.1)‖ := by rw [h]
        _ ≤ ‖w.2.1‖ + ‖w'.2.1 - w.2.1‖ := norm_add_le _ _
    linarith
  · have htri : ‖w'.2.2.1 - (S.base.stateCenter : ℂ)‖ ≤
        ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ + ‖w'.2.2.1 - w.2.2.1‖ := by
      have h : (w.2.2.1 - (S.base.stateCenter : ℂ)) + (w'.2.2.1 - w.2.2.1) =
          w'.2.2.1 - (S.base.stateCenter : ℂ) := by abel
      calc ‖w'.2.2.1 - (S.base.stateCenter : ℂ)‖
          = ‖(w.2.2.1 - (S.base.stateCenter : ℂ)) + (w'.2.2.1 - w.2.2.1)‖ := by rw [h]
        _ ≤ ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ + ‖w'.2.2.1 - w.2.2.1‖ := norm_add_le _ _
    linarith
  · have htri : ‖w'.2.2.2 - complexify S.base.parameterCenter‖ ≤
        ‖w.2.2.2 - complexify S.base.parameterCenter‖ + ‖w'.2.2.2 - w.2.2.2‖ := by
      have h : (w.2.2.2 - complexify S.base.parameterCenter) + (w'.2.2.2 - w.2.2.2) =
          w'.2.2.2 - complexify S.base.parameterCenter := by abel
      calc ‖w'.2.2.2 - complexify S.base.parameterCenter‖
          = ‖(w.2.2.2 - complexify S.base.parameterCenter) + (w'.2.2.2 - w.2.2.2)‖ := by rw [h]
        _ ≤ ‖w.2.2.2 - complexify S.base.parameterCenter‖ + ‖w'.2.2.2 - w.2.2.2‖ :=
            norm_add_le _ _
    linarith

end Hilbert16.OneRateLayers
