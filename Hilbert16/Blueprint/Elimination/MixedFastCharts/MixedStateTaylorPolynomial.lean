import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedStateTaylorPolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedStateTaylorPolynomial (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    (N : ℕ) : MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ :=
  finiteFastPolynomial N (fun ν =>
    let μ := fun i => ν (Fin.castAdd 1 i)
    let j := ν (Fin.last (S.left.count + S.right.count))
    iteratedDeriv j (F μ) 0 / (j.factorial : ℂ))
