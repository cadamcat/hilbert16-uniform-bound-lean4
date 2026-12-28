import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFieldAt
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `stableComposition`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The coefficient of a state derivative of `g(s,T)`, using the original
field at state zero. Graph coefficients have positive slow order, making
this finite Taylor cutoff exact at the requested coefficient. -/
def stableComposition (S : StableSpec) (T : StableFormalArray S) (d j m : ℕ)
    (x : StableSlowPoint S) : ℂ :=
  let N := j + m
  let P := stableFormalPolynomial S T N x
  (∑ r ∈ Finset.range (N + 1),
    MvPolynomial.C (iteratedDeriv (r + d) (stableFieldAt S x) 0 / (r.factorial : ℂ)) * P ^ r).coeff
      (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 => if i = 0 then j else m))
