import Mathlib.Tactic.DeriveFintype
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Small arguments of the fast-damping charge presentations

The charge presentations of a fast-damping passage use these strict-small arguments, each a shift
monomial `exp (-∑ ν_l Z_l)` in the complex flag scales times an ordinary factor: the charge exponential
`e^{-νW}` of the dominant clock, the damping `D = e^{-ωL}` of the other clock and the summands of `L·D`,
the inverse ratio scale `Z_k⁻¹`, the summands of the strict-small corrections `θ` of both clocks, and the
inverse leading scales `Z_lead⁻¹` of both clocks (the increments of the ordinary correction summands under a
shift of the ordinary clock parts, used by the word jets of the presentation values).
All are shift monomials because every node of a primary clock is dependent.
Source: `08-mixed.tex:105–127,771–815,1041–1048,1130–1135,1170–1175`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The kinds of small arguments. Source: `08-mixed.tex:105–127,1041–1048,1170–1175`. -/
inductive FastSlot (m : ℕ) where
  /-- `e^{-νW}`. -/
  | charge
  /-- `D = e^{-ωL}`. -/
  | shift
  /-- The summand `a_l Z_l D` of `L·D`. -/
  | shiftNode (l : Fin m)
  /-- The summand `R_L D` of `L·D`. -/
  | shiftOrdinary
  /-- `Z_k⁻¹`. -/
  | inverse
  /-- `Z_l / Z_lead` in the correction of clock `c`. -/
  | thetaNode (c : Fin 2) (l : Fin m)
  /-- `R_c / Z_lead` in the correction of clock `c`. -/
  | thetaOrdinary (c : Fin 2)
  /-- `1 / Z_lead` of clock `c`: the increment of `R_c / Z_lead` per unit shift of the ordinary part `R_c`
  (the word jets of the presentation values differentiate along such shifts). -/
  | leadInverse (c : Fin 2)
  deriving DecidableEq, Fintype

/-- The coefficient row of a primary clock of an unbalanced geometry. -/
def MixedUnbalancedGeometry.clockRow {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) : Space m :=
  (A.primary (g.primaryIndex c)).coefficient

/-- The slots actually used: node summands only on the support of their clock, the leading node excluded
from the corrections. -/
def FastSlot.Valid {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) : FastSlot m → Prop
  | .shiftNode l => g.clockRow (otherMixedClock d) l ≠ 0
  | .thetaNode c l => g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c
  | _ => True

/-- The used slots. -/
def FastSlotIndex {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) : Type :=
  {s : FastSlot m // s.Valid g}

noncomputable instance {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) : Fintype (FastSlotIndex g) := by
  classical
  unfold FastSlotIndex
  infer_instance

/-- The charge exponent multiplier: `ν`, or `1` at charge zero, where the slot is unused. -/
def fastChargeWeight (ν : ℝ) : ℝ := if ν = 0 then 1 else ν

/-- The shift exponent of a slot. Source: `08-mixed.tex:105–127,1041–1048,1170–1175`. -/
def fastSlotExponent {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) : FastSlot m → Space m
  | .charge => fastChargeWeight ν • g.clockRow d
  | .shift => ω • g.clockRow (otherMixedClock d)
  | .shiftNode l => ω • g.clockRow (otherMixedClock d) - F.coefficient l
  | .shiftOrdinary => ω • g.clockRow (otherMixedClock d)
  | .inverse => F.coefficient g.ratioNode
  | .thetaNode c l => F.coefficient (g.leadingNode c) - F.coefficient l
  | .thetaOrdinary c => F.coefficient (g.leadingNode c)
  | .leadInverse c => F.coefficient (g.leadingNode c)

/-- The ordinary factor of a slot, from the chart backgrounds `B` and the ordinary clock parts `R`.
Source: `08-mixed.tex:105–127,1041–1048,1170–1175`. -/
def fastSlotFactor {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ω ν : ℝ) : FastSlot m → ComplexSpace n → ℂ
  | .charge => fun w => Complex.exp (-(fastChargeWeight ν : ℂ) * (Y.clock d).value w)
  | .shift => fun w => Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock d)).value w)
  | .shiftNode l => fun w => (g.clockRow (otherMixedClock d) l : ℂ) *
      Complex.exp (E.background w l - (ω : ℂ) * (Y.clock (otherMixedClock d)).value w)
  | .shiftOrdinary => fun w => (Y.clock (otherMixedClock d)).value w *
      Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock d)).value w)
  | .inverse => fun w => Complex.exp (-E.background w g.ratioNode)
  | .thetaNode c l => fun w => Complex.exp (E.background w l - E.background w (g.leadingNode c))
  | .thetaOrdinary c => fun w => (Y.clock c).value w * Complex.exp (-E.background w (g.leadingNode c))
  | .leadInverse c => fun w => Complex.exp (-E.background w (g.leadingNode c))

/-- The correction coefficient of a slot in the clock `c`: `a_l / a_lead` on node summands and
`1 / a_lead` on the ordinary summand. Source: `08-mixed.tex:105–111`. -/
def fastThetaCoeff {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) : FastSlot m → ℂ
  | .thetaNode c' l => if c' = c then (g.clockRow c l / g.leadingCoeff c : ℝ) else 0
  | .thetaOrdinary c' => if c' = c then ((g.leadingCoeff c)⁻¹ : ℝ) else 0
  | _ => 0

end Hilbert16.MixedLayers
