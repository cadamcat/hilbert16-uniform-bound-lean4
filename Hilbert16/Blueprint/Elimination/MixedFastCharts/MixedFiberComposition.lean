import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedFiberComposition`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Independent fast/fiber coefficient after inserting a finite fiber
change. This also computes the joint input/output inverse identity. -/
def mixedFiberComposition (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    (φ : MixedFastIndex S → ℂ) (t : ℕ → MixedFastIndex S → ℂ)
    (m : ℕ) (μ : MixedFastIndex S) : ℂ :=
  let N := m + additiveFastDegree μ
  let P := mixedFiberPolynomial S φ t N
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
    if h : i.val < S.left.count + S.right.count then
      MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P))
      (mixedStateTaylorPolynomial S F N)).coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m)))
