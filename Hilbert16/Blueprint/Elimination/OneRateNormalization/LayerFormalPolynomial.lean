import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `layerFormalPolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def layerFormalPolynomial (S : LayerSpec) (c : LayerFormalArray S) (N : ℕ)
    (x : OneRatePoint S.ordinaryDimension) : MvPolynomial (Fin ((layerFastDimension S) + 1)) ℂ :=
  finiteFastPolynomial N (fun ν => c (ν (Fin.last (layerFastDimension S)))
    (fun i => ν (Fin.castAdd 1 i)) x)
