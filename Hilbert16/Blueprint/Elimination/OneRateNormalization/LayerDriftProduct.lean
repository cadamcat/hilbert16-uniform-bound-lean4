import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `layerDriftProduct`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def layerDriftProduct (S : LayerSpec) (t C : LayerFormalArray S)
    (j : ℕ) (μ : LayerFastIndex S) (x : OneRatePoint S.ordinaryDimension) : ℂ :=
  (layerFormalPolynomial S (fun a ν y =>
      deriv (fun z => t a ν (y.1, z, y.2.2)) y.2.1)
        (j + additiveFastDegree μ) x *
    layerFormalPolynomial S C (j + additiveFastDegree μ) x).coeff
      (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ))
