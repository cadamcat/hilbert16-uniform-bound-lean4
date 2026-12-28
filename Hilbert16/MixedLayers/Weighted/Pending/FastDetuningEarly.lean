import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.MatchesFinite
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Before the band of the other clock's leading node the damping argument is extracted, so the detuning vanishes.
Source: `08-mixed.tex:1009–1032`. -/
theorem fastDetuning_eq_zero_of_early {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : (g.leadingNode (otherMixedClock d)).val < j)
    (x : ComplexSpace (n + k)) : fastDetuning g Y hω ν hν j x = 0 := by
  classical
  let c := otherMixedClock d
  let i := g.leadingNode c
  let s : FastSlotIndex g := ⟨.shift, by simp [FastSlot.Valid]⟩
  let t : Fin (Fintype.card (FastSlotIndex g)) := fastSlotEquiv g s
  have hexp : (fastBasePres g Y hω ν hν).exponent t = ω • g.clockRow c := by
    change fastSlotExponent g ω ν ((fastSlotEquiv g).symm t).1 = ω • g.clockRow c
    have hs : (fastSlotEquiv g).symm t = s := by simp [t]
    rw [hs]
    simp [s, fastSlotExponent, c]
  have hcoord : (fastBasePres g Y hω ν hν).exponent t i ≠ 0 := by
    rw [hexp]
    have hpos : 0 < ω * g.clockRow c i := mul_pos hω (g.leading_pos c)
    simpa using (ne_of_gt hpos)
  have hfirst : flagFirstIndex ((fastBasePres g Y hω ν hν).exponent t) ≤ i.val := by
    let hex : ∃ l : ℕ, ∃ hl : l < m,
        (fastBasePres g Y hω ν hν).exponent t ⟨l, hl⟩ ≠ 0 :=
      ⟨i.val, i.isLt, hcoord⟩
    rw [flagFirstIndex, dif_pos hex]
    exact Nat.find_min' hex ⟨i.isLt, hcoord⟩
  have hEarlyIndex : flagFirstIndex ((fastBasePres g Y hω ν hν).exponent t) < j :=
    hfirst.trans_lt hj
  have hearly : (fastBasePres g Y hω ν hν).Early j t := by
    simpa [FlagPresentation.Early] using hEarlyIndex
  have hzero : ((fastBasePres g Y hω ν hν).pointAt j x).1 t = 0 := by
    simp [FlagPresentation.pointAt, FlagPresentation.Early, hEarlyIndex]
  change ‖fastSlotAt g ((fastBasePres g Y hω ν hν).pointAt j x).1 .shift trivial‖ = 0
  change ‖((fastBasePres g Y hω ν hν).pointAt j x).1 t‖ = 0
  rw [hzero]
  simp

end Hilbert16.MixedLayers
