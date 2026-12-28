import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The outer endpoint of the dummy flow in the small arguments

At the outer endpoint `W = inverseAction (q, δ, Q)`, `W = Q U'` with the endpoint unit `U' = inverseAction (1, δ ζ₀^d, 1 - δ ζ₀^{d-1} ζ₁)`,
and the formal arguments of the residual transformation at `W` are `χ U'^e` (positive profiles), `χ U'^e ζ₀^{d|e|}` (negative profiles),
`δ ζ₀^d / U'` (clock correction), the state `v` and the ordinary parameters, analytic in the small arguments `ζ` on a fixed polydisc.
Source: `06-additive.tex:1079–1089,1173–1196`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The power `d |e_j|` of `ζ₀` carried by a negative slow profile at the outer endpoint. -/
def residualNegativePower (S : AdditiveBSpec) (j : Fin S.slow.count) : ℕ :=
  (-(S.slow.exponent j) * (additiveBDenominator S : ℚ)).num.toNat

/-- The endpoint unit `W / Q` as a function of the small arguments and the bounded arguments. -/
def residualOuterUnit (S : AdditiveBSpec) (ζ : Fin 5 → ℂ) (y : AdditiveBBoundedPoint S) : ℂ :=
  Hilbert16.AdditiveA.inverseAction (1, y.1 * ζ 0 ^ additiveBDenominator S,
    1 - y.1 * ζ 0 ^ (additiveBDenominator S - 1) * ζ 1)

/-- The formal arguments of the residual transformation at the outer endpoint, with the state `v`. -/
def residualOuterFormalArguments (S : AdditiveBSpec) (ζ : Fin 5 → ℂ) (y : AdditiveBBoundedPoint S) (v : ℂ) :
    AdditiveBSlowArguments S :=
  Fin.append
    (Fin.append
      (fun j : Fin S.slow.count => y.2.1 j * residualOuterUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ) *
        (if S.slow.exponent j < 0 then ζ 0 ^ residualNegativePower S j else 1))
      (fun _ : Fin 1 => y.1 * ζ 0 ^ additiveBDenominator S / residualOuterUnit S ζ y))
    (Fin.append (fun _ : Fin 1 => v) y.2.2.2.2.2)

end Hilbert16.AdditiveB
