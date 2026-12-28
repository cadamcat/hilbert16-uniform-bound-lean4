import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The room fraction of the slow core of the damped charge coefficients

The slow core (`Pending/ChargeBaseSlowCore.lean`) asks for fringe coefficients analytic on the
polydisc `ζ ∈ ball 0 (2 r)`, `r = additiveAChargeRadius d`, in every coordinate, including
`ζ 0 = (q/Q)^{1/d}`, and for formal coefficients with the Cauchy bound `/(4 r)^{|κ|}`. The
coefficients depend on `ζ 0` through `δ q/W = δ ζ₀^d / U'` and the slow profiles
`χ ζ₀^{d |e|}`, so the amplitudes `δ, χ` must be smaller than `(4 r)^{-d}`, resp.
`(4 r)^{-d |e|}`, times a room constant. The core fraction
divides the fraction of the charge description by `(8 r)^{d (1 + E)}`, `E` a natural bound of
every `|e_j|`; it depends only on the room data. Source: `06-additive.tex:11–15,1079–1089,
1162–1196,1212–1252` (amplitudes below a box constant fixed by the room data).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The common denominator of the slow exponents, read from the room data (it is
`additiveASlowDenominator S` at `D = additiveARoomData S`). -/
def additiveARoomDenominator (D : AdditiveARoomData) : ℕ :=
  ∏ j : Fin D.slow.count, (D.slow.exponent j).den

/-- A natural bound of every `|e_j|`, `e_j` the slow exponents of the room data. -/
def additiveARoomExponentBound (D : AdditiveARoomData) : ℕ :=
  ∑ j : Fin D.slow.count, ⌈|((D.slow.exponent j : ℚ) : ℝ)|⌉₊

/-- The room fraction of the slow core: the fraction of the charge description divided by
`(8 r)^{d (1 + E)}`, `r = additiveAChargeRadius d`, `d = additiveARoomDenominator D`,
`E = additiveARoomExponentBound D`. -/
def additiveAChargeCoreFraction (D : AdditiveARoomData) : ℝ :=
  additiveAChargeFraction D /
    (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D))

end Hilbert16.AdditiveA
