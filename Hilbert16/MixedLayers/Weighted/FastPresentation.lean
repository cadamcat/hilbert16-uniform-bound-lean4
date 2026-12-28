import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotFactor
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
/-!
# The shared small arguments and the retained ratio of the fast-damping presentations

For each charge the fast-damping presentations share one list of small arguments (`FastSlotDefs`). The
room and value are attached per stage and bin with `withRoomValue`; the base presentation carries an
empty room. The retained ratio is the ordinary ratio unit times `(1 + θ_W) / (Z_k⁻¹ (1 + θ_L))`, written
in the correction slots. Source: `08-mixed.tex:105–127,771–815,1041–1048,1166–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}

/-- The numbering of the used slots. -/
def fastSlotEquiv (g : MixedUnbalancedGeometry A d) :
    FastSlotIndex g ≃ Fin (Fintype.card (FastSlotIndex g)) :=
  Fintype.equivFin _

/-- The base presentation of a charge: the shared small arguments, with an empty room.
Source: `08-mixed.tex:771–815,1041–1048,1138–1183`. -/
def fastBasePres (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation E where
  count := Fintype.card (FastSlotIndex g)
  exponent t := fastSlotExponent g ω ν ((fastSlotEquiv g).symm t).1
  exponent_positive t := fastSlot_exponent_pos g hω hν _
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_mixedChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1.1
  factor t := fastSlotFactor g Y ω ν ((fastSlotEquiv g).symm t).1
  factor_analytic t := fastSlotFactor_analytic g Y ω ν _
  room := ∅
  room_open := isOpen_empty
  value := fun _ => 0
  analytic := analyticOnNhd_const

/-- The retained ratio of the fast presentations: inverse slot `Z_k⁻¹`, the ordinary ratio unit, and the
correction coefficients of the dominant clock (numerator) and of the other clock (denominator).
Source: `08-mixed.tex:105–127,1170–1175`. -/
def fastPoleRatio (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) :
    RationalPoleRatio (Fintype.card (FastSlotIndex g)) n where
  inverseSlot := fastSlotEquiv g ⟨.inverse, trivial⟩
  unit := g.ratioUnit E
  numerator t := fun _ => fastThetaCoeff g d ((fastSlotEquiv g).symm t).1
  denominator t := fun _ => fastThetaCoeff g (otherMixedClock d) ((fastSlotEquiv g).symm t).1

end Hilbert16.MixedLayers
