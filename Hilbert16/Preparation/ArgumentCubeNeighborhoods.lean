import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.Units
/-!
# Uniform margins around the argument cube

Every open neighborhood of the closed argument cube contains a larger
closed coordinate cube. Compactness gives a positive closed thickening,
which is an enlarged closed ball for the finite product norm.
-/

namespace Hilbert16.Preparation

open Set

/-- An open neighborhood of the argument cube contains a positive enlargement. -/
theorem exists_argumentCube_margin {n : ℕ} {W : Set (Space n)}
    (hW : IsOpen W) (hcube : argumentCube n ⊆ W) :
    ∃ ε : ℝ, 0 < ε ∧ {y : Space n | ∀ j, |y j| ≤ 1 + ε} ⊆ W := by
  have hbox (r : ℝ) (hr : 0 ≤ r) :
      {x : Space n | ∀ j, |x j| ≤ r} = Metric.closedBall (0 : Space n) r := by
    ext x
    change (∀ j, |x j| ≤ r) ↔ dist x 0 ≤ r
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    simp only [Real.norm_eq_abs]
  have hcubeBall : argumentCube n = Metric.closedBall (0 : Space n) 1 :=
    hbox 1 zero_le_one
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_argumentCube n).exists_cthickening_subset_open hW hcube
  rw [hcubeBall, cthickening_closedBall hδ.le zero_le_one (0 : Space n)] at hsub
  refine ⟨δ, hδ, ?_⟩
  rw [hbox (1 + δ) (add_nonneg zero_le_one hδ.le)]
  simpa only [add_comm] using hsub

end Hilbert16.Preparation
