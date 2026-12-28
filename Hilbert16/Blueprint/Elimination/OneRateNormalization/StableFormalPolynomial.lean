import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `stableFormalPolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def stableFormalPolynomial (S : StableSpec) (T : StableFormalArray S) (N : ℕ)
    (x : StableSlowPoint S) : MvPolynomial (Fin 2) ℂ :=
  finiteFastPolynomial N (fun ν => T (ν 0) (ν 1) x)
