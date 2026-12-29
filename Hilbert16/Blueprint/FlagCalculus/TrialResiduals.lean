import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.ImplicitRoots.ComplexTubeRoots
import Hilbert16.DifferentialClearing.TaylorResidual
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

end Hilbert16.Blueprint
