import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
/-!
# Quarter-weight absorption

A quarter of the weighted target barrier pays the fixed growth term.
The remaining negative half pays the preceding join cost.
Source: 03-separation.tex:928–943,1401–1407.
-/

namespace Hilbert16.PackageProofs.BoundedSlopeSuppression

theorem growth_le_weight_quarter {D s C H x : ℝ}
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hs : s ≤ C * x) (hH : 4 * D * C ≤ H) :
    D * s ≤ H * x / 4 := by
  have hfirst := mul_le_mul_of_nonneg_left hs hD
  have hsecond := mul_le_mul_of_nonneg_right hH hx
  nlinarith only [hfirst, hsecond]

theorem exp_weighted_quarter_le {A G H x d J : ℝ}
    (hgrowth : G ≤ H * x / 4) (hcost : d * J ≤ H * x) :
    Real.exp (A + G - (1 - (1 / 4 : ℝ)) * H * x) ≤
      Real.exp A * Real.exp (-(d / 2) * J) := by
  calc
    _ ≤ Real.exp (A - (d / 2) * J) := Real.exp_le_exp.mpr (by nlinarith only [hgrowth, hcost])
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]


end Hilbert16.PackageProofs.BoundedSlopeSuppression
