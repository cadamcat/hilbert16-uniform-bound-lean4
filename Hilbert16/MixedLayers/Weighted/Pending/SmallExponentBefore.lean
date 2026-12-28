import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_exponent_before {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν)
      (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
      ∀ l < g.leadingNode 0,
        (smallBasePres g (fastChartData A) ν hν).exponent t l = 0 := by
  intro ν hν t l hl
  change smallSlotExponent g ν ((fastSlotEquiv g).symm t).1 l = 0
  rcases (fastSlotEquiv g).symm t with ⟨s, hs⟩
  have hlead : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hnode : ∀ c : Fin 2, g.leadingNode 0 ≤ g.leadingNode c := by
    intro c
    fin_cases c
    · exact le_rfl
    · exact hlead.le
  have hrow : ∀ (c : Fin 2) (q : Fin m), g.clockRow c q ≠ 0 →
      g.leadingNode c ≤ q := by
    intro c q hq
    by_contra h
    have hlt : q < g.leadingNode c := lt_of_not_ge h
    exact hq (by simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before c q hlt)
  cases s with
  | charge =>
      have hother : l < g.leadingNode 1 := hl.trans hlead
      have htri : F.coefficient (g.leadingNode 0) l = 0 :=
        F.triangular (g.leadingNode 0) l (le_of_lt hl)
      simp [smallSlotExponent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        MixedUnbalancedGeometry.clockRow, otherMixedClock,
        g.leading_before 0 l hl, htri, g.leading_before 1 l hother]
  | shift =>
      have hother : l < g.leadingNode 1 := hl.trans hlead
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 l hother]
  | shiftNode q =>
      have hqrow : g.clockRow 1 q ≠ 0 := hs
      have hq : g.leadingNode 1 ≤ q := hrow 1 q hqrow
      have hlt : l < q := lt_of_lt_of_le (hl.trans hlead) hq
      have htri : F.coefficient q l = 0 := F.triangular q l (le_of_lt hlt)
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 l (hl.trans hlead), htri]
  | shiftOrdinary =>
      have hother : l < g.leadingNode 1 := hl.trans hlead
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 l hother]
  | inverse =>
      have hratio : l < g.ratioNode := lt_trans hl g.leading_lt_ratio
      have htri : F.coefficient g.ratioNode l = 0 :=
        F.triangular g.ratioNode l (le_of_lt hratio)
      simp [smallSlotExponent, fastSlotExponent, htri]
  | thetaNode c q =>
      rcases hs with ⟨hrowc, _⟩
      have hc : g.leadingNode 0 ≤ g.leadingNode c := hnode c
      have hq : g.leadingNode c ≤ q := hrow c q hrowc
      have hfirst : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l ((le_of_lt hl).trans hc)
      have hsecond : F.coefficient q l = 0 :=
        F.triangular q l (((le_of_lt hl).trans hc).trans hq)
      simp [smallSlotExponent, fastSlotExponent, hfirst, hsecond]
  | thetaOrdinary c =>
      have hc : g.leadingNode 0 ≤ g.leadingNode c := hnode c
      have htri : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l ((le_of_lt hl).trans hc)
      simp [smallSlotExponent, fastSlotExponent, htri]
  | leadInverse c =>
      have hc : g.leadingNode 0 ≤ g.leadingNode c := hnode c
      have htri : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l ((le_of_lt hl).trans hc)
      simp [smallSlotExponent, fastSlotExponent, htri]

end Hilbert16.MixedLayers
