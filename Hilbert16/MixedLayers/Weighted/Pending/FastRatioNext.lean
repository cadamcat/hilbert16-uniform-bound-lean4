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
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The retained ratio at the band after the ratio node

At band `ratioNode + 1` the inverse slot is still late, so the retained ratio stays regular and comparable to the
ratio unit times the ratio node's scale; on a bin and a doubled chart ball it is at most a constant times `2 ^ (p + 2)`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- At the band after the ratio node the inverse slot is still late, so the retained ratio is
regular and comparable to the ratio unit times the ratio node's scale. -/
theorem fastRatio_norm_bounds_next {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k))
    (hslot : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
      (g.ratioNode.val + 1) x).1 t‖ ≤ 2 * κ.slot) :
    (fastPoleRatio g (fastExtension D)).Regular
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
      3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ ≤
        ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)‖ ∧
      ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)‖ ≤
        5 / 3 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y := B.pointAt (g.ratioNode.val + 1) x with hy
  obtain ⟨hN, hDn⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1 hslot y.2
  have hlate : ¬ B.Early (g.ratioNode.val + 1) Q.inverseSlot := by
    have h : g.ratioNode.val < flagFirstIndex (B.exponent Q.inverseSlot) :=
      fastPreChart_pole_inverse_late g ν hν
    unfold FlagPresentation.Early
    omega
  have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [hy, FlagPresentation.pointAt, hlate]
  have hZ := fastPoleInverse_mul_scale g ν hν x
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hyZ : y.1 Q.inverseSlot * Z = 1 := by rw [hyinv]; exact hZ
  have hyinv0 : y.1 Q.inverseSlot ≠ 0 := left_ne_zero_of_mul_eq_one hyZ
  have hZ0 : Z ≠ 0 := right_ne_zero_of_mul_eq_one hyZ
  have hN1 : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hN2 : ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.numerator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD1 : 3 / 4 ≤ ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.denominator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD2 : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD0 : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD1; norm_num at hD1
  have hval : ‖Q.value y‖ = ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ /
      ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have hinv : y.1 Q.inverseSlot = Z⁻¹ := eq_inv_of_mul_eq_one_left hyZ
    show ‖Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))‖ = _
    rw [hinv, norm_div, norm_mul, norm_mul, norm_inv]
    field_simp
  have hU0 : 0 ≤ ‖Q.unit y.2‖ := norm_nonneg _
  have hZn : 0 ≤ ‖Z‖ := norm_nonneg _
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by linarith
  refine ⟨⟨hyinv0, hD0⟩, ?_, ?_⟩
  · show 3 / 5 * ‖Q.unit y.2‖ * ‖Z‖ ≤ ‖Q.value y‖
    rw [hval, le_div_iff₀ hDpos]
    have h1 : 3 / 5 * ‖Q.unit y.2‖ * ‖Z‖ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤
        3 / 5 * ‖Q.unit y.2‖ * ‖Z‖ * (5 / 4) := by gcongr
    have h2 : ‖Q.unit y.2‖ * (3 / 4) * ‖Z‖ ≤
        ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ := by gcongr
    nlinarith
  · show ‖Q.value y‖ ≤ 5 / 3 * ‖Q.unit y.2‖ * ‖Z‖
    rw [hval, div_le_iff₀ hDpos]
    have h1 : ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ ≤
        ‖Q.unit y.2‖ * (5 / 4) * ‖Z‖ := by gcongr
    have h2 : 5 / 3 * ‖Q.unit y.2‖ * ‖Z‖ * (3 / 4) ≤
        5 / 3 * ‖Q.unit y.2‖ * ‖Z‖ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by gcongr
    nlinarith

/-- On the doubled chart ball the ratio unit is at most the leading-coefficient ratio times
`exp (3 B)`. -/
theorem fastRatioUnit_upper_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :
    ‖g.ratioUnit (fastExtension D) w‖ ≤
      g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (3 * κ.backgroundBound) := by
  have hcoef : 0 < g.leadingCoeff 1 / g.leadingCoeff 0 :=
    div_pos (g.leading_pos 1) (g.leading_pos 0)
  let B₁ := (fastExtension D).background w (g.leadingNode 1)
  let B₀ := (fastExtension D).background w (g.leadingNode 0)
  let Bk := (fastExtension D).background w g.ratioNode
  have hB₁ : ‖B₁‖ ≤ κ.backgroundBound := κ.ball_background w hw (g.leadingNode 1)
  have hB₀ : ‖B₀‖ ≤ κ.backgroundBound := κ.ball_background w hw (g.leadingNode 0)
  have hBk : ‖Bk‖ ≤ κ.backgroundBound := κ.ball_background w hw g.ratioNode
  have hRe₁ : |B₁.re| ≤ κ.backgroundBound := (Complex.abs_re_le_norm B₁).trans hB₁
  have hRe₀ : |B₀.re| ≤ κ.backgroundBound := (Complex.abs_re_le_norm B₀).trans hB₀
  have hRek : |Bk.re| ≤ κ.backgroundBound := (Complex.abs_re_le_norm Bk).trans hBk
  have hReUp : (B₁ - B₀ - Bk).re ≤ 3 * κ.backgroundBound := by
    rw [Complex.sub_re, Complex.sub_re]
    have h₁ := (abs_le.mp hRe₁).2
    have h₀ := (abs_le.mp hRe₀).1
    have hk := (abs_le.mp hRek).1
    linarith
  have hother : otherMixedClock (1 : Fin 2) = 0 := by
    norm_num [otherMixedClock]
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      (g.leadingCoeff 1 / g.leadingCoeff 0) * Real.exp (B₁ - B₀ - Bk).re := by
    simp only [MixedUnbalancedGeometry.ratioUnit, hother]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcoef, Complex.norm_exp]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hReUp) hcoef.le

/-- At the band after the ratio node, a doubled-ball ordinary part and a bin scale bound the
retained ratio by a constant multiple of `2 ^ (p + 2)`. -/
theorem fastPole_value_le_bin_scale {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k))
    (hball : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius))
    (hslot : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
      (g.ratioNode.val + 1) x).1 t‖ ≤ 2 * κ.slot)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    ‖(fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
          (g.ratioNode.val + 1) x)‖ ≤
      5 / 3 * (g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (3 * κ.backgroundBound)) *
        (2 : ℝ) ^ (p + 2) := by
  obtain ⟨-, -, hle⟩ := fastRatio_norm_bounds_next g Φ κ ν hν x hslot
  have hU := fastRatioUnit_upper_ball g Φ κ (complexOrdinaryPart x) hball
  have hZ : ‖flagScales (fastExtension D) x g.ratioNode‖ ≤ (2 : ℝ) ^ (p + 2) := by
    rw [binRange, Set.mem_Icc] at hbin
    simpa [binModulus] using hbin.2
  calc
    ‖(fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
          (g.ratioNode.val + 1) x)‖ ≤
        5 / 3 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ := hle
    _ ≤ 5 / 3 * (g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (3 * κ.backgroundBound)) *
          ‖flagScales (fastExtension D) x g.ratioNode‖ := by
        gcongr
    _ ≤ 5 / 3 * (g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (3 * κ.backgroundBound)) *
          (2 : ℝ) ^ (p + 2) := by
        apply mul_le_mul_of_nonneg_left hZ
        apply mul_nonneg
        · norm_num
        · exact mul_nonneg (div_pos (g.leading_pos 1) (g.leading_pos 0)).le
            (Real.exp_pos _).le

end Hilbert16.MixedLayers
