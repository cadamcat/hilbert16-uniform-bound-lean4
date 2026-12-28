import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedStateComposition`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Substitute a zero-constant fast graph into the independent state of
an actual coefficient family. Only finitely many Taylor terms contribute. -/
def mixedStateComposition (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) : ℂ :=
  let N := additiveFastDegree μ
  let P := finiteFastPolynomial N φ
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
    if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩ else P))
      (mixedStateTaylorPolynomial S F N)).coeff (Finsupp.equivFunOnFinite.symm μ)
