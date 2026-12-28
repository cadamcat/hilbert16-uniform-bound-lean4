import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Unused coordinates of the fast and small presentation exponents

Only the clock rows, the coefficient rows of their actual node
summands, and the ratio row contribute to the presentation shifts.
Source: `08-mixed.tex:105–127,529–538,1041–1048,1170–1175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}

private theorem fastSlotExponent_unused (g : MixedUnbalancedGeometry A d) (j : Fin m)
    (clocks : ∀ c, g.clockRow c j = 0)
    (rows : ∀ c l, g.clockRow c l ≠ 0 → F.coefficient l j = 0)
    (ratio : F.coefficient g.ratioNode j = 0)
    (ω ν : ℝ) (slot : FastSlot m) (valid : slot.Valid g) :
    fastSlotExponent g ω ν slot j = 0 := by
  have lead c := rows c (g.leadingNode c) (g.leading_pos c).ne'
  cases slot with
  | charge => simp [fastSlotExponent, clocks]
  | shift => simp [fastSlotExponent, clocks]
  | shiftNode l => simp [fastSlotExponent, clocks, rows _ l valid]
  | shiftOrdinary => simp [fastSlotExponent, clocks]
  | inverse => exact ratio
  | thetaNode c l => simp [fastSlotExponent, lead, rows c l valid.1]
  | thetaOrdinary c => exact lead c
  | leadInverse c => exact lead c

/-- The selected fast presentation has zero at a coordinate unused by
its two clocks, their supported coefficient rows and the ratio row. -/
theorem fastBasePres_exponent_unused (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (clocks : ∀ c, g.clockRow c j = 0)
    (rows : ∀ c l, g.clockRow c l ≠ 0 → F.coefficient l j = 0)
    (ratio : F.coefficient g.ratioNode j = 0) :
    ∀ t, (fastBasePres g Y hω ν hν).exponent t j = 0 := by
  intro t
  let slot := (fastSlotEquiv g).symm t
  exact fastSlotExponent_unused g j clocks rows ratio ω ν slot.1 slot.2

/-- The small presentation uses the same rows, including in its
modified charge slot. -/
theorem smallBasePres_exponent_unused (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (clocks : ∀ c, g.clockRow c j = 0)
    (rows : ∀ c l, g.clockRow c l ≠ 0 → F.coefficient l j = 0)
    (ratio : F.coefficient g.ratioNode j = 0) :
    ∀ t, (smallBasePres g Y ν hν).exponent t j = 0 := by
  intro t
  change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 j = 0
  generalize (fastSlotEquiv g).symm t = slot
  obtain ⟨index, valid⟩ := slot
  have lead := rows d (g.leadingNode d) (g.leading_pos d).ne'
  cases index with
  | charge => simp [smallSlotExponent, clocks, lead]
  | shift | shiftNode _ | shiftOrdinary | inverse | thetaNode _ _ | thetaOrdinary _ | leadInverse _ =>
    exact fastSlotExponent_unused g j clocks rows ratio (smallOmega S : ℝ) ν _ valid

#print axioms fastBasePres_exponent_unused
#print axioms smallBasePres_exponent_unused

end Hilbert16.MixedLayers
