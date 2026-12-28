import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial

/-!
# `ComplexTrialResidualBound`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A numerical residual estimate on the actual Taylor centers, with the
explicit radius inequality used to make the contraction preserve its ball.
Source: 04-calculus.tex:857–906. -/
structure ComplexTrialResidualBound {p q N : ℕ} {P : ComplexTubeEquation p q}
    (T : ComplexTubeTrial P N) where
  constant : ℝ
  constant_nonnegative : 0 ≤ constant
  bound : ∀ y ∈ P.sourceDomain,
    ‖P.equation (y, T.center y)‖ ≤ constant * |T.height y| ^ N
  radius_fits : 2 * ‖P.linearization.symm.toContinuousLinearMap‖ * constant ≤ T.constant
