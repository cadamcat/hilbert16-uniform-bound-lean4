import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Small arguments of the small-damping charge presentations

The small-damping presentations use the small arguments of the fast-damping ones with the dominant
clock `P = L` (`FastSlot`, `FastSlotIndex g` for a geometry of dominant clock `0`), except the charge
argument. At a main charge `ν` the retained residue terms are `e^{-νL - BW} L^l C^{-e}` with `C = L/W`,
clock powers `l` below the cluster bound, Laurent exponents `e` at least minus the inverse shift, and
`B = (m - σ)/q` on the lattice of the rate denominator `q`. With `D = e^{-ωW}`, `ω = 1/q`, the charge
argument carries the fixed negative power `D^{-σ}` and the largest power `Z_lead^{P}` of the leading scale
needed for `L^l C^{s}`; the lower powers are completed by the inverse leading scales.
Source: `08-mixed.tex:519–553,691–705,1138–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The lattice unit `ω = 1/q` of the slow exponential `D = e^{-ωW}`, `q` the rate denominator.
Source: `08-mixed.tex:691–705`. -/
def smallOmega (S : MixedSpec) : ℚ := 1 / (mixedRateDenominator S : ℚ)

/-- The largest power of the leading scale at a main charge: the clock powers stay below the cluster
bound and the extracted inverse-ratio power is the inverse shift. At charge zero it is zero.
Source: `08-mixed.tex:529–538,691–705`. -/
def smallLeadPower (S : MixedSpec) (ν : ℝ) : ℕ :=
  mixedSmallClusterBound S ν - 1 + mixedSmallInverseShift S ν

/-- The shift exponent of a slot: the charge argument `Z_lead^{P} e^{-νP_clock} D^{-σ}` of the dominant
clock, the fast-damping exponents otherwise (with `ω = 1/q`).
Source: `08-mixed.tex:105–127,529–538,691–705`. -/
def smallSlotExponent {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) : FastSlot m → Space m
  | .charge => fastChargeWeight ν • g.clockRow d -
      (smallLeadPower S ν : ℝ) • F.coefficient (g.leadingNode d) -
      ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) • g.clockRow (otherMixedClock d)
  | s => fastSlotExponent g (smallOmega S : ℝ) ν s

/-- The ordinary factor of a slot: for the charge argument `exp (P B_lead - ν R_P + σ ω R_R)` from the
background of the leading node and the ordinary clock parts; the fast-damping factors otherwise.
Source: `08-mixed.tex:105–127,529–538,691–705`. -/
def smallSlotFactor {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) : FastSlot m → ComplexSpace n → ℂ
  | .charge => fun w => Complex.exp ((smallLeadPower S ν : ℂ) * E.background w (g.leadingNode d) -
      (fastChargeWeight ν : ℂ) * (Y.clock d).value w +
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * (Y.clock (otherMixedClock d)).value w)
  | s => fastSlotFactor g Y (smallOmega S : ℝ) ν s

end Hilbert16.MixedLayers
