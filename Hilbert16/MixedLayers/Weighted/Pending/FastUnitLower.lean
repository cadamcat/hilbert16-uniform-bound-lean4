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
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On the box the ratio unit is bounded below by the leading-coefficient ratio times `exp (-3 B)`.
Source: `08-mixed.tex:120–126,791–815`. -/
theorem fastRatioUnit_lower {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (w : ComplexSpace n) (hw : w ∈ κ.box) :
    g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have hlead1 : 0 < g.leadingCoeff 1 := by
    simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 1
  have hlead0 : 0 < g.leadingCoeff 0 := by
    simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 0
  have hratio : 0 < g.leadingCoeff 1 / g.leadingCoeff 0 := div_pos hlead1 hlead0
  have hbg1 : ‖(fastExtension D).background w (g.leadingNode 1)‖ ≤ κ.backgroundBound :=
    κ.box_background w hw _
  have hbg0 : ‖(fastExtension D).background w (g.leadingNode 0)‖ ≤ κ.backgroundBound :=
    κ.box_background w hw _
  have hbgr : ‖(fastExtension D).background w g.ratioNode‖ ≤ κ.backgroundBound :=
    κ.box_background w hw _
  have hre1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbg1))
  have hre0 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbg0))
  have hrer := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbgr))
  have hexponent :
      -3 * κ.backgroundBound ≤
        ((fastExtension D).background w (g.leadingNode 1) -
          (fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w g.ratioNode).re := by
    simp only [Complex.sub_re]
    linarith [hre1.1, hre0.2, hrer.2]
  calc
    g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤
        g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp
          ((fastExtension D).background w (g.leadingNode 1) -
            (fastExtension D).background w (g.leadingNode 0) -
            (fastExtension D).background w g.ratioNode).re :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hratio.le
    _ = ‖g.ratioUnit (fastExtension D) w‖ := by
      simp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, Complex.sub_re]
      rw [abs_of_pos hlead1, abs_of_pos hlead0]

end Hilbert16.MixedLayers
