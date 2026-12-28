import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # The common formal room of the slow coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The common formal room of the slow coefficients: profiles below `4 ρ`, ordinary parameters within
`4 η` of the parameter center. -/
def formalSlowRoom (S : AdditiveASpec) (ρ η : ℝ) :
    Set (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
  {x | ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ < 4 * ρ ∧
    ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < 4 * η}

end Hilbert16.AdditiveA
