import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.ProjectionCount.Projection
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `projection_count`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Projection count for full-row-rank open analytic systems. The hypothesis
quantifies over the entire finite differential/algebraic closure, including
specializations, multiplier variables, graph ties, and original strict domains.
Source: 11-counting.tex:22–204. -/
theorem projection_count {a n m : ℕ} (S : OpenSystem a n m)
    (hrank : S.RowRegular) (hzero : S.AbsoluteZeroClosure) :
    S.UniformComponentBound := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.projection_count_proof <;> assumption
