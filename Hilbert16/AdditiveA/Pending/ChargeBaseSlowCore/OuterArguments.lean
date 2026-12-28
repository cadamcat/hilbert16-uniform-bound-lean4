import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FiberInverse
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The outer endpoint in the small arguments

At the outer endpoint `W = inverseAction (q, δ, Q)` of a clock pair, `W = Q U'` with the endpoint unit
`U' = inverseAction (1, δ ζ₀^d, 1 - δ ζ₀^{d-1} ζ₁)` (it solves `U' + δ ζ₀^d log U' + δ ζ₀^{d-1} ζ₁ = 1`), and the
formal arguments at `W` are `χ U'^e` (positive profiles), `χ U'^e ζ₀^{d|e|}` (negative profiles), `δ ζ₀^d / U'`
(clock correction) and the ordinary parameters, all analytic in the small arguments `ζ` on a fixed polydisc.
Source: `06-additive.tex:1079–1089,1173–1196`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The power `d |e_j|` of `ζ₀` carried by a negative slow profile at the outer endpoint (a natural number,
since `d` is a common denominator). -/
def outerNegativePower (S : AdditiveASpec) (j : Fin S.slow.count) : ℕ :=
  (-(S.slow.exponent j) * (additiveASlowDenominator S : ℚ)).num.toNat

/-- The endpoint unit `W / Q` as a function of the small arguments and the bounded arguments. -/
def outerUnit (S : AdditiveASpec) (ζ : Fin 5 → ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  inverseAction (1, y.1 * ζ 0 ^ additiveASlowDenominator S,
    1 - y.1 * ζ 0 ^ (additiveASlowDenominator S - 1) * ζ 1)

/-- The formal arguments at the outer endpoint as functions of the small arguments. -/
def outerArguments (S : AdditiveASpec) (ζ : Fin 5 → ℂ) (y : AdditiveABoundedPoint S) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append
    (Fin.append
      (fun j : Fin S.slow.count => y.2.1 j * outerUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ) *
        (if S.slow.exponent j < 0 then ζ 0 ^ outerNegativePower S j else 1))
      (fun _ : Fin 1 => y.1 * ζ 0 ^ additiveASlowDenominator S / outerUnit S ζ y))
    y.2.2.2

end Hilbert16.AdditiveA
