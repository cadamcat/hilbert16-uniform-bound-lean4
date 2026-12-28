import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# The correction factors of the retained ratio stay near one on twice the slot polydisc
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On twice the slot polydisc the numerator and denominator corrections of the retained ratio have modulus at most
`1/4`. Source: `08-mixed.tex:105–127,1170–1175`. -/
theorem fastPoleRatio_corrections_small {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (E : FlagChartExtension D)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g E).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g E).denominator t w * y t‖ ≤ 1 / 4 := by
  have hslot : κ.slot * (∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤ 1 / 8 := by
    calc
      κ.slot * (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤
          κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt κ.slot_pos)
        exact le_add_of_nonneg_left (by norm_num)
      _ ≤ 1 / 8 := κ.slot_small
  have hbound (c : Fin 2) :
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 4 := by
    let e := fastSlotEquiv g
    have hreindex :
        (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s) := by
      simpa [e] using (e.symm.sum_comp fun s : FastSlotIndex g =>
        fastThetaCoeff g c s.1 * y (e s))
    have hterm (s : FastSlotIndex g) :
        ‖fastThetaCoeff g c s.1 * y (e s)‖ ≤
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) * (2 * κ.slot) := by
      have hcoeff : ‖fastThetaCoeff g c s.1‖ ≤
          ‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖ := by
        fin_cases c
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (norm_nonneg _)
      rw [norm_mul]
      calc
        ‖fastThetaCoeff g c s.1‖ * ‖y (e s)‖ ≤
            ‖fastThetaCoeff g c s.1‖ * (2 * κ.slot) :=
          mul_le_mul_of_nonneg_left (hy (e s)) (norm_nonneg _)
        _ ≤ (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) * (2 * κ.slot) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by norm_num) (le_of_lt κ.slot_pos))
    rw [hreindex]
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g,
            ((‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) * (2 * κ.slot)) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = (2 * κ.slot) * ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ 1 / 4 := by
          calc
            (2 * κ.slot) * ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) =
              2 * (κ.slot * ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) := by ring
            _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hslot (by norm_num)
            _ = 1 / 4 := by norm_num
  constructor
  · simpa [fastPoleRatio] using hbound 1
  · simpa [fastPoleRatio, otherMixedClock] using hbound 0

end Hilbert16.MixedLayers
