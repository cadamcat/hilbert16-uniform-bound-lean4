import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveASlowPartial`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveASlowPartial {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (coefficient : AdditiveASlowEntry → ℕ →
      ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ)
    (entry : AdditiveASlowEntry) (J : ℕ) (upper : Bool) (q R : ℝ)
    (x : AdditiveLateralPoint S) : ℂ :=
  ∑ j ∈ Finset.range J, Complex.exp (-L.geometry.logarithm upper q R x.2.1) ^ j *
    coefficient entry j (lateralFormalArguments L.geometry S upper q R x)
