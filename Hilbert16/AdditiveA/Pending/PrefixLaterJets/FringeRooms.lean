import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The rooms of the finite-anchor kernels in an outer bin -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The room of the finite-anchor kernel of an ordinary inner clock in the outer bin `p`: the wide room, the
bounded inner clock below the anchor `binAnchor p`, and the anchor ratio `‖ζ₀‖^d R < 64 |q|` of
`X.fringe_analytic` at `R = binAnchor p`. Source: `06-additive.tex:1077–1078,1321–1335`. -/
def additiveFringeRoomOrd (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (p : ℤ) : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
  {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ ‖chartClock0Ord G y.2.2‖ < binAnchor p ∧
    ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p <
      64 * ‖chartClock0Ord G y.2.2‖}

/-- The room of the finite-anchor kernel of a primary inner clock in the outer bin `p`: the wide room, the inner
clock of the parameter slot in the inner room of the charge data and below the anchor `binAnchor p`, and the
anchor ratio `‖ζ₀‖^d R < 64 |q|` of `X.fringe_analytic` at `R = binAnchor p`.
Source: `06-additive.tex:1077–1078,1321–1335`. -/
def additiveFringeRoomPrim (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (sign : Bool) (p : ℤ) :
    Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
  {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
    y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign ∧ ‖y.2.1‖ < binAnchor p ∧
    ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p < 64 * ‖y.2.1‖}

end Hilbert16.AdditiveA
