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

/-- On the `3/2` closed chart ball the ratio unit is bounded below by the leading-coefficient ratio times `exp (-3 B)`.
Source: `08-mixed.tex:120–126,791–815`. -/
theorem fastRatioUnit_lower_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius)) :
    g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have hcoef : 0 < g.leadingCoeff 1 / g.leadingCoeff 0 :=
    div_pos (g.leading_pos 1) (g.leading_pos 0)
  have hball : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos]) hw
  let B₁ := (fastExtension D).background w (g.leadingNode 1)
  let B₀ := (fastExtension D).background w (g.leadingNode 0)
  let Bk := (fastExtension D).background w g.ratioNode
  have hB₁ : ‖B₁‖ ≤ κ.backgroundBound := by
    exact κ.ball_background w hball (g.leadingNode 1)
  have hB₀ : ‖B₀‖ ≤ κ.backgroundBound := by
    exact κ.ball_background w hball (g.leadingNode 0)
  have hBk : ‖Bk‖ ≤ κ.backgroundBound := by
    exact κ.ball_background w hball g.ratioNode
  have hRe₁ : |B₁.re| ≤ κ.backgroundBound :=
    (Complex.abs_re_le_norm B₁).trans hB₁
  have hRe₀ : |B₀.re| ≤ κ.backgroundBound :=
    (Complex.abs_re_le_norm B₀).trans hB₀
  have hRek : |Bk.re| ≤ κ.backgroundBound :=
    (Complex.abs_re_le_norm Bk).trans hBk
  have hexp : -3 * κ.backgroundBound ≤ (B₁ - B₀ - Bk).re := by
    rw [Complex.sub_re, Complex.sub_re]
    have h₁ := (abs_le.mp hRe₁).1
    have h₀ := (abs_le.mp hRe₀).2
    have hk := (abs_le.mp hRek).2
    linarith
  have hother : otherMixedClock (1 : Fin 2) = 0 := by
    norm_num [otherMixedClock]
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      (g.leadingCoeff 1 / g.leadingCoeff 0) * Real.exp (B₁ - B₀ - Bk).re := by
    simp only [MixedUnbalancedGeometry.ratioUnit, hother]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcoef, Complex.norm_exp]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hcoef.le

end Hilbert16.MixedLayers
