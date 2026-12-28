import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedFiberPolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedFiberPolynomial (S : MixedSpec) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (N : ℕ) :
    MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ :=
  finiteFastPolynomial N (fun ν =>
    let μ := fun i => ν (Fin.castAdd 1 i)
    let m := ν (Fin.last (S.left.count + S.right.count))
    if m = 0 then φ μ else t m μ)
