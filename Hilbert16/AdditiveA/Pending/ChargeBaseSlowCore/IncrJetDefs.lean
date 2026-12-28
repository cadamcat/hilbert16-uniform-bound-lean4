import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profile Taylor coefficients of the slow increment and their infinite-anchor limits -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The Taylor coefficient of order `α` in the profile ratio at `0` of the normalized slow increment at the anchor `R`. -/
def incrTaylor {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (upper : Bool) (ε R : ℝ) (α : ℕ)
    (q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  iteratedDeriv α (fun z => incrEntry P upper ε R q z y) 0 / (α.factorial : ℂ)

/-- The infinite-anchor profile jet: the limit of the Taylor coefficients at the anchors `2 ^ k`. -/
def incrJet {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (upper : Bool) (ε : ℝ) (α : ℕ) (q : ℂ)
    (y : AdditiveABoundedPoint S) : ℂ :=
  limUnder atTop (fun k : ℕ => incrTaylor P upper ε ((2 : ℝ) ^ k) α q y)

end Hilbert16.AdditiveA
