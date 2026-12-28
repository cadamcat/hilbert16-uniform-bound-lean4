import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ShortFactorRoom
/-!
# Spare room for a coordinatewise drift

A real vector whose coordinates each move by at most the factor radius,
starting from a point of the open factor ball, remains inside the doubled
ball on which the factor field is defined.
Source: 09-subdivision.tex:69–76,384–401 and 10-terminal.tex:158–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric
open scoped Topology

/-- A path that starts in the open ball of radius `radius` and moves at most
`radius` in every coordinate stays in the ball of radius `2 * radius`. -/
theorem coordinate_drift_mem_double_ball {m : ℕ} {center : ComplexSpace m}
    {radius δ : ℝ} (hδ : 0 ≤ δ) (hroom : δ ≤ radius) {x0 : Space m}
    {path : ℝ → Space m} (hinit : complexify x0 ∈ ball center radius)
    (hcoord : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, |path s j - x0 j| ≤ δ) :
    ∀ s ∈ Icc (0 : ℝ) 1, complexify (path s) ∈ ball center (2 * radius) := by
  intro s hs
  rw [mem_ball]
  have hmove : dist (path s) x0 ≤ δ := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg hδ).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hcoord s hs j
  have hinit_lt : dist (complexify x0) center < radius := (mem_ball).1 hinit
  have hsum : δ + radius ≤ 2 * radius := by linarith
  have hstep : dist (path s) x0 + dist (complexify x0) center < δ + radius := by
    linarith [hmove, hinit_lt]
  calc
    dist (complexify (path s)) center
        ≤ dist (complexify (path s)) (complexify x0) + dist (complexify x0) center :=
          dist_triangle _ _ _
    _ = dist (path s) x0 + dist (complexify x0) center := by rw [dist_complexify]
    _ < δ + radius := hstep
    _ ≤ 2 * radius := hsum

#print axioms coordinate_drift_mem_double_ball

end Hilbert16.BoxKernels
