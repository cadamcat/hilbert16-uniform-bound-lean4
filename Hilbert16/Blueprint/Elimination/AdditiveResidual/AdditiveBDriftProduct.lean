import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient

/-!
# `additiveBDriftProduct`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact finite convolution for the state derivative of `t` times the
balanced drift. State differentiation precedes all substitutions. -/
def additiveBDriftProduct (S : AdditiveBSpec) (t C : AdditiveResidualCoefficients S)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S) : ℂ :=
  (finiteFastPolynomial (additiveFastDegree μ) (fun ν => deriv (fun u => t ν (x.1, u)) x.2) *
      finiteFastPolynomial (additiveFastDegree μ) (fun ν => C ν x)).coeff
    (Finsupp.equivFunOnFinite.symm μ)
