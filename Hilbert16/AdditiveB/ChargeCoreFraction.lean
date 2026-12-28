import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The room fraction of the slow core of the residual charge coefficients

As for model (A) (`AdditiveA/ChargeCoreFraction.lean`): the slow core
(`Pending/ChargeBaseSlowCore.lean`) asks for coefficients analytic on `ζ ∈ ball 0 (2 r)`,
`r = additiveBChargeRadius d`, in every coordinate including `ζ 0 = (q/Q)^{1/d}`, while the Cauchy
coefficients carry `δ ζ₀^d`, the slow profiles `χ ζ₀^{d |e|}` and the fast amplitudes
`d_s ζ₀^{d ν_s}`, `e_s ζ₀^{d |β_s|}` as field arguments. The core
fraction divides the residual charge fraction by `(8 r)^{d (1 + E)}`, `E` a natural bound of every
`|e_j|`, `|β_s|` and fast weight; it depends only on the room data.
Source: `06-additive.tex:129–163,1090–1208,1212–1252`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The common denominator of the slow exponents and fast powers, read from the room data (it is
`additiveBDenominator S` at `D = additiveBRoomData S`). -/
def additiveBRoomDenominator (D : AdditiveBRoomData) : ℕ :=
  (∏ j : Fin D.slow.count, (D.slow.exponent j).den) *
    (∏ j : Fin D.left.count, (D.leftPower j).den) *
    (∏ j : Fin D.right.count, (D.rightPower j).den)

/-- A natural bound of every `|e_j|`, `|leftPower|`, `|rightPower|` and fast weight of the room
data. -/
def additiveBRoomExponentBound (D : AdditiveBRoomData) : ℕ :=
  (∑ j : Fin D.slow.count, ⌈|((D.slow.exponent j : ℚ) : ℝ)|⌉₊) +
    (∑ j : Fin D.left.count, (⌈|((D.leftPower j : ℚ) : ℝ)|⌉₊ + D.left.weight j)) +
    (∑ j : Fin D.right.count, (⌈|((D.rightPower j : ℚ) : ℝ)|⌉₊ + D.right.weight j))

/-- The room fraction of the slow core: the residual charge fraction divided by
`(8 r)^{d (1 + E)}`, `r = additiveBChargeRadius d`, `d = additiveBRoomDenominator D`,
`E = additiveBRoomExponentBound D`. -/
def additiveBChargeCoreFraction (D : AdditiveBRoomData) : ℝ :=
  additiveBChargeRoomFraction D /
    (8 * additiveBChargeRadius (additiveBRoomDenominator D)) ^
      (additiveBRoomDenominator D * (1 + additiveBRoomExponentBound D))

end Hilbert16.AdditiveB
