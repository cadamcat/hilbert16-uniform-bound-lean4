import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexComparisonTubeRoots
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.Jump
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorBounds
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorResidual
/-!
# Piecewise residual estimates on actual Taylor trial centers

The residual curves are evaluations of the same equation used by the root
construction. Common derivative and seam constants give its numerical
residual input directly.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Common actual residual curves for one finite Taylor request. The
sample is the oriented angular length and lies in its selected band.
Only local derivative bounds and actual endpoint jumps are inputs.
Source: 04-calculus.tex:847–887,900–906. -/
structure PiecewiseTrialResidual {p q N : ℕ} {P : ComplexTubeEquation p q}
    (T : ComplexTubeTrial P N) (seams : ℕ) where
  pieces : ComplexSpace p → PiecewiseTaylorData q seams N
  current : ComplexSpace p → Fin (seams + 1)
  sample_room : ∀ y ∈ P.sourceDomain,
    |T.height y| ∈ Icc ((pieces y).cut (current y).val)
      ((pieces y).cut ((current y).val + 1))
  actual_residual : ∀ y ∈ P.sourceDomain,
    P.equation (y, T.center y) = (pieces y).residual (current y) |T.height y|
  derivativeConstant : ℝ
  derivative_nonnegative : 0 ≤ derivativeConstant
  derivative_bound : ∀ y ∈ P.sourceDomain, (pieces y).constant ≤ derivativeConstant
  seamConstant : ℝ
  seam_nonnegative : 0 ≤ seamConstant
  seam_bound : ∀ y ∈ P.sourceDomain, ∀ j a, a < N →
    ‖(pieces y).jump j a‖ ≤ seamConstant * (pieces y).cut (j.val + 1) ^ (N - a)
  radius_fits : 2 * ‖P.linearization.symm.toContinuousLinearMap‖ *
    (derivativeConstant / (N.factorial : ℝ) + (seams * N : ℕ) * seamConstant) ≤ T.constant

/-- The piecewise Taylor package supplies the precise residual estimate
required by the comparison-tube root package, with common constants.
Source: 04-calculus.tex:869–906. -/
def piecewiseTrialResidualBound {p q N seams : ℕ} {P : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} (H : PiecewiseTrialResidual T seams) :
    ComplexTrialResidualBound T where
  constant := H.derivativeConstant / (N.factorial : ℝ) + (seams * N : ℕ) * H.seamConstant
  constant_nonnegative := add_nonneg
    (div_nonneg H.derivative_nonnegative (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) H.seam_nonnegative)
  bound := by
    intro y hy
    rw [H.actual_residual y hy]
    have h := (Packages.piecewise_taylor_residual (H.pieces y)).power_bound
      H.seamConstant H.seam_nonnegative (H.seam_bound y hy)
      (H.current y) |T.height y| (H.sample_room y hy)
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
    exact add_le_add (div_le_div_of_nonneg_right (H.derivative_bound y hy)
      (Nat.cast_nonneg N.factorial)) le_rfl
  radius_fits := H.radius_fits

/-- Bounded residual derivatives and exponentially precise derivative
jumps compose with contraction to produce actual smooth complex roots.
Source: 04-calculus.tex:857–925. -/
theorem complex_roots_from_piecewise_residual {p q N seams : ℕ}
    (P : ComplexTubeEquation p q) (T : ComplexTubeTrial P N)
    (H : PiecewiseTrialResidual T seams) : Nonempty (ComplexTubeRoot T) := by
  exact Packages.complex_comparison_tube_roots P T (piecewiseTrialResidualBound H)

#print axioms piecewiseTrialResidualBound
#print axioms complex_roots_from_piecewise_residual

end Hilbert16.Blueprint
