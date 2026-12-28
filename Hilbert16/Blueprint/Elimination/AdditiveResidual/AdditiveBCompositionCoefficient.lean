import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBCompositionCoefficient`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact finite coefficient of `G(X,E,H,u+t)` at one fast multi-index.
The transformation's zero constant term makes this Taylor cutoff sufficient.
Source: `06-additive.tex:255–264,373–379,412–414`. -/
def additiveBCompositionCoefficient (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (t : AdditiveResidualCoefficients S)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S) : ℂ :=
  let N := additiveFastDegree μ
  let T := finiteFastPolynomial N (fun ν => t ν x)
  let F := finiteFastPolynomial N (additiveBFieldTaylor G S upper q R x)
  (((MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
      if h : i.val < S.left.count + S.right.count then
        MvPolynomial.X ⟨i.val, h⟩ else T)) F)).coeff (Finsupp.equivFunOnFinite.symm μ)
