import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
/-!
# The lattice gap of the imbalance

The imbalance of a fast index is an integer combination of the rational
intercepts, so a nonzero imbalance is at least the reciprocal of the product of
their denominators. This gap is part of the room data.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The reciprocal of the product of the intercept denominators. -/
def imbalanceGap (D : MixedRoomData) : ℝ :=
  1 / ((∏ j, ((D.left.intercept j).den : ℝ)) * ∏ j, ((D.right.intercept j).den : ℝ))

theorem imbalanceGap_pos (D : MixedRoomData) : 0 < imbalanceGap D := by
  unfold imbalanceGap
  have h1 : 0 < ∏ j, ((D.left.intercept j).den : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast (D.left.intercept j).den_pos
  have h2 : 0 < ∏ j, ((D.right.intercept j).den : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast (D.right.intercept j).den_pos
  positivity

theorem imbalanceGap_le_one (D : MixedRoomData) : imbalanceGap D ≤ 1 := by
  unfold imbalanceGap
  have h1 : 1 ≤ ∏ j, ((D.left.intercept j).den : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ => (D.left.intercept j).den_nz)
  have h2 : 1 ≤ ∏ j, ((D.right.intercept j).den : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ => (D.right.intercept j).den_nz)
  rw [div_le_one (by positivity)]
  nlinarith

end Hilbert16.MixedLayers
