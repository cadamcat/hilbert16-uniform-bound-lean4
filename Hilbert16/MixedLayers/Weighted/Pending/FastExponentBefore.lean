import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_exponent_before {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν)
      (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
      ∀ l < g.leadingNode 1,
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t l = 0 := by
  intro ν hν t l hl
  let s : FastSlotIndex g := (fastSlotEquiv g).symm t
  change fastSlotExponent g (fastOmega S : ℝ) ν s.1 l = 0
  rcases s with ⟨s, hs⟩
  cases s with
  | charge =>
      have hrow : g.clockRow 1 l = 0 := by
        simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before 1 l hl
      simp [fastSlotExponent, fastChargeWeight, hrow]
  | shift =>
      have hlow : l < g.leadingNode 0 := hl.trans g.dominant_earlier
      have hrow : g.clockRow 0 l = 0 := by
        simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before 0 l hlow
      simp [fastSlotExponent, otherMixedClock, hrow]
  | shiftNode i =>
      change g.clockRow (otherMixedClock 1) i ≠ 0 at hs
      have hnode : g.leadingNode 0 ≤ i := by
        by_contra h
        have hlt : i < g.leadingNode 0 := lt_of_not_ge h
        apply hs
        simpa [otherMixedClock, MixedUnbalancedGeometry.clockRow] using
          g.leading_before 0 i hlt
      have hlow : l < g.leadingNode 0 := hl.trans g.dominant_earlier
      have hrow : g.clockRow 0 l = 0 := by
        simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before 0 l hlow
      have hcoeff : F.coefficient i l = 0 := F.triangular i l (le_of_lt (lt_of_lt_of_le hlow hnode))
      simp [fastSlotExponent, otherMixedClock, hrow, hcoeff]
  | shiftOrdinary =>
      have hlow : l < g.leadingNode 0 := hl.trans g.dominant_earlier
      have hrow : g.clockRow 0 l = 0 := by
        simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before 0 l hlow
      simp [fastSlotExponent, otherMixedClock, hrow]
  | inverse =>
      have hcoeff : F.coefficient g.ratioNode l = 0 :=
        F.triangular g.ratioNode l (le_of_lt (hl.trans g.leading_lt_ratio))
      simp [fastSlotExponent, hcoeff]
  | thetaNode c i =>
      change g.clockRow c i ≠ 0 ∧ i ≠ g.leadingNode c at hs
      have hlead : l < g.leadingNode c := by
        fin_cases c
        · exact hl.trans g.dominant_earlier
        · exact hl
      have hnode : g.leadingNode c ≤ i := by
        by_contra h
        have hlt : i < g.leadingNode c := lt_of_not_ge h
        apply hs.1
        simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before c i hlt
      have hcoeff₁ : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l (le_of_lt hlead)
      have hcoeff₂ : F.coefficient i l = 0 :=
        F.triangular i l (le_trans (le_of_lt hlead) hnode)
      simp [fastSlotExponent, hcoeff₁, hcoeff₂]
  | thetaOrdinary c =>
      have hlead : l < g.leadingNode c := by
        fin_cases c
        · exact hl.trans g.dominant_earlier
        · exact hl
      have hcoeff : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l (le_of_lt hlead)
      simp [fastSlotExponent, hcoeff]
  | leadInverse c =>
      have hlead : l < g.leadingNode c := by
        fin_cases c
        · exact hl.trans g.dominant_earlier
        · exact hl
      have hcoeff : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l (le_of_lt hlead)
      simp [fastSlotExponent, hcoeff]

end Hilbert16.MixedLayers
