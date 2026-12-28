import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorBounds
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.DifferentialClearing.TaylorResidual

/-!
# `piecewise_taylor_residual`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Integrate the actual residual N times over the successive intervals.
Each derivative jump contributes its own Taylor polynomial at its seam.
Nonnegative seam locations and factorials at least one then absorb every
order-a jump bounded by ε times the seam's (N-a)th power.
The same statement applies to either lateral sign after orienting length.
Source: 04-calculus.tex:857–887. -/
theorem piecewise_taylor_residual {q seams N : ℕ} (D : PiecewiseTaylorData q seams N) :
    PiecewiseTaylorBounds D := _root_.Hilbert16.Blueprint.Packages.piecewise_taylor_residual_proof ..
