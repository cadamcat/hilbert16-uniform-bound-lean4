import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallMotionLateMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # Room margins after dispersing the current arguments -/

noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem child_ratioMotion_close_ne_zero {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : N ≠ 0 := by
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at h
  norm_num at h

/-- A complex number within `1/4` of one has norm at most `5/4`. -/
private theorem child_ratioMotion_close_upper {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : ‖N‖ ≤ 5 / 4 := by
  have h' := norm_sub_norm_le N 1
  rw [norm_one] at h'
  linarith

/-- A complex number within `1/4` of one has norm at least `3/4`. -/
private theorem child_ratioMotion_close_lower {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : 3 / 4 ≤ ‖N‖ := by
  have h' := norm_sub_norm_le (1 : ℂ) N
  rw [norm_one, norm_sub_rev] at h'
  linarith

/-- Relative perturbation of a ratio whose numerator and denominator lie within `1/4` of one.
The difference `c' - c` equals `c * ((N'-N)*D + N*(D-D')) / (N*D')`, and the denominator norm
is at least `9/16`, so the bound is `(40/9) * r * ‖c‖`, which is at most `8 * ‖c‖ * r`. -/
private theorem child_ratioMotion_perturb (c c' N N' D D' : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hN : ‖N - 1‖ ≤ 1 / 4) (hD : ‖D - 1‖ ≤ 1 / 4) (hD' : ‖D' - 1‖ ≤ 1 / 4)
    (hmoveN : ‖N' - N‖ ≤ r) (hmoveD : ‖D' - D‖ ≤ r)
    (hc' : c' = c * (N' / N) * (D / D')) :
    ‖c' - c‖ ≤ 8 * ‖c‖ * r := by
  have hN0 : N ≠ 0 := child_ratioMotion_close_ne_zero hN
  have hD'0 : D' ≠ 0 := child_ratioMotion_close_ne_zero hD'
  have hNu : ‖N‖ ≤ 5 / 4 := child_ratioMotion_close_upper hN
  have hDu : ‖D‖ ≤ 5 / 4 := child_ratioMotion_close_upper hD
  have hNl : 3 / 4 ≤ ‖N‖ := child_ratioMotion_close_lower hN
  have hD'l : 3 / 4 ≤ ‖D'‖ := child_ratioMotion_close_lower hD'
  have hid : c' - c = c * ((N' - N) * D + N * (D - D')) / (N * D') := by
    rw [hc']
    field_simp
    ring
  have hX : ‖(N' - N) * D + N * (D - D')‖ ≤ 5 / 2 * r := by
    calc ‖(N' - N) * D + N * (D - D')‖ ≤ ‖(N' - N) * D‖ + ‖N * (D - D')‖ := norm_add_le _ _
      _ = ‖N' - N‖ * ‖D‖ + ‖N‖ * ‖D' - D‖ := by
          rw [norm_mul, norm_mul, norm_sub_rev D D']
      _ ≤ r * (5 / 4) + (5 / 4) * r := by
          have h1 : ‖N' - N‖ * ‖D‖ ≤ r * (5 / 4) := mul_le_mul hmoveN hDu (norm_nonneg _) hr
          have h2 : ‖N‖ * ‖D' - D‖ ≤ (5 / 4) * r :=
            mul_le_mul hNu hmoveD (norm_nonneg _) (by norm_num)
          linarith
      _ = 5 / 2 * r := by ring
  have hP : 9 / 16 ≤ ‖N‖ * ‖D'‖ := by
    have h := mul_le_mul hNl hD'l (by norm_num) (norm_nonneg _)
    linarith
  have hPpos : 0 < ‖N‖ * ‖D'‖ := by linarith
  have hnorm : ‖c' - c‖ = ‖c‖ * ‖(N' - N) * D + N * (D - D')‖ / (‖N‖ * ‖D'‖) := by
    rw [hid, norm_div, norm_mul, norm_mul]
  rw [hnorm, div_le_iff₀ hPpos]
  have h1 : ‖c‖ * ‖(N' - N) * D + N * (D - D')‖ ≤ ‖c‖ * (5 / 2 * r) :=
    mul_le_mul_of_nonneg_left hX (norm_nonneg _)
  have h2 : 0 ≤ ‖c‖ * r := mul_nonneg (norm_nonneg _) hr
  nlinarith [mul_le_mul_of_nonneg_left hP h2]

/-- A weighted sum difference is bounded by the total coefficient size times the sup-norm of the
difference of the variables. -/
private theorem child_ratioMotion_weighted_diff {ι : Type} [Fintype ι] (c y z : ι → ℂ) (M : ℝ)
    (hM : ∑ t, ‖c t‖ ≤ M) :
    ‖∑ t, c t * z t - ∑ t, c t * y t‖ ≤ M * ‖z - y‖ := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ t, (c t * z t - c t * y t)‖ ≤ ∑ t, ‖c t * z t - c t * y t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖c t‖ * ‖z - y‖ := by
        apply Finset.sum_le_sum
        intro t _
        rw [← mul_sub, norm_mul]
        have h : ‖z t - y t‖ ≤ ‖z - y‖ := by simpa using norm_le_pi_norm (z - y) t
        exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = (∑ t, ‖c t‖) * ‖z - y‖ := by rw [Finset.sum_mul]
    _ ≤ M * ‖z - y‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)

/-- Abstract form of the ratio motion: for a retained ratio `Q` whose correction sums on two
points are within `1/4`, the coefficient sizes are at most `1/(8 s)`, and the inverse-slot
coordinates agree, the ratio stays regular at the second point and moves by at most
`‖Q value at first point‖ * ‖z - y‖ / s`. -/
private theorem child_ratioMotion_abstract {d q : ℕ} (Q : RationalPoleRatio d q) (s : ℝ) (hs : 0 < s)
    (y z : Fin d → ℂ) (w : ComplexSpace q)
    (hNy : ‖∑ t, Q.numerator t w * y t‖ ≤ 1 / 4) (hDy : ‖∑ t, Q.denominator t w * y t‖ ≤ 1 / 4)
    (hNz : ‖∑ t, Q.numerator t w * z t‖ ≤ 1 / 4) (hDz : ‖∑ t, Q.denominator t w * z t‖ ≤ 1 / 4)
    (hsumN : ∑ t, ‖Q.numerator t w‖ ≤ 1 / (8 * s))
    (hsumD : ∑ t, ‖Q.denominator t w‖ ≤ 1 / (8 * s))
    (hinv : z Q.inverseSlot = y Q.inverseSlot) (hreg : Q.Regular (y, w)) :
    Q.Regular (z, w) ∧ ‖Q.value (z, w) - Q.value (y, w)‖ ≤ ‖Q.value (y, w)‖ * ‖z - y‖ / s := by
  have hreg' : y Q.inverseSlot ≠ 0 ∧ 1 + ∑ t, Q.denominator t w * y t ≠ 0 := hreg
  have hsy : y Q.inverseSlot ≠ 0 := hreg'.1
  have hDy0 : 1 + ∑ t, Q.denominator t w * y t ≠ 0 := hreg'.2
  have hsz : z Q.inverseSlot ≠ 0 := by rw [hinv]; exact hsy
  have hNy1 : ‖(1 + ∑ t, Q.numerator t w * y t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hNy
  have hDy1 : ‖(1 + ∑ t, Q.denominator t w * y t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hDy
  have hNz1 : ‖(1 + ∑ t, Q.numerator t w * z t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hNz
  have hDz1 : ‖(1 + ∑ t, Q.denominator t w * z t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hDz
  have hNy0 : 1 + ∑ t, Q.numerator t w * y t ≠ 0 := child_ratioMotion_close_ne_zero hNy1
  have hDz0 : 1 + ∑ t, Q.denominator t w * z t ≠ 0 := child_ratioMotion_close_ne_zero hDz1
  have hRegZ : Q.Regular (z, w) := by
    show z Q.inverseSlot ≠ 0 ∧ 1 + ∑ t, Q.denominator t w * z t ≠ 0
    exact ⟨hsz, hDz0⟩
  have hvalY : Q.value (y, w) = Q.unit w * (1 + ∑ t, Q.numerator t w * y t) /
      (y Q.inverseSlot * (1 + ∑ t, Q.denominator t w * y t)) := rfl
  have hvalZ : Q.value (z, w) = Q.unit w * (1 + ∑ t, Q.numerator t w * z t) /
      (y Q.inverseSlot * (1 + ∑ t, Q.denominator t w * z t)) := by
    rw [← hinv]
    rfl
  have hrel : Q.value (z, w) = Q.value (y, w) *
      ((1 + ∑ t, Q.numerator t w * z t) / (1 + ∑ t, Q.numerator t w * y t)) *
      ((1 + ∑ t, Q.denominator t w * y t) / (1 + ∑ t, Q.denominator t w * z t)) := by
    rw [hvalZ, hvalY]
    field_simp
  have hmoveN : ‖(1 + ∑ t, Q.numerator t w * z t) - (1 + ∑ t, Q.numerator t w * y t)‖ ≤
      ‖z - y‖ / (8 * s) := by
    rw [add_sub_add_left_eq_sub]
    calc _ ≤ 1 / (8 * s) * ‖z - y‖ :=
          child_ratioMotion_weighted_diff (fun t => Q.numerator t w) y z (1 / (8 * s)) hsumN
      _ = ‖z - y‖ / (8 * s) := by ring
  have hmoveD : ‖(1 + ∑ t, Q.denominator t w * z t) - (1 + ∑ t, Q.denominator t w * y t)‖ ≤
      ‖z - y‖ / (8 * s) := by
    rw [add_sub_add_left_eq_sub]
    calc _ ≤ 1 / (8 * s) * ‖z - y‖ :=
          child_ratioMotion_weighted_diff (fun t => Q.denominator t w) y z (1 / (8 * s)) hsumD
      _ = ‖z - y‖ / (8 * s) := by ring
  have hr : 0 ≤ ‖z - y‖ / (8 * s) := div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hs.le)
  have hc := child_ratioMotion_perturb (Q.value (y, w)) (Q.value (z, w))
    (1 + ∑ t, Q.numerator t w * y t) (1 + ∑ t, Q.numerator t w * z t)
    (1 + ∑ t, Q.denominator t w * y t) (1 + ∑ t, Q.denominator t w * z t)
    (‖z - y‖ / (8 * s)) hr hNy1 hDy1 hDz1 hmoveN hmoveD hrel
  refine ⟨hRegZ, ?_⟩
  have hs0 : s ≠ 0 := hs.ne'
  calc ‖Q.value (z, w) - Q.value (y, w)‖ ≤ 8 * ‖Q.value (y, w)‖ * (‖z - y‖ / (8 * s)) := hc
    _ = ‖Q.value (y, w)‖ * ‖z - y‖ / s := by
        field_simp

private theorem child_small_inverse_slot_firstIndex {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    flagFirstIndex ((smallBasePres g (fastChartData A) ν hν).exponent
      (fastPoleRatio g (fastExtension D)).inverseSlot) = g.retirementNode.val := by
  have h := smallPreChart_pole_inverse_first g ν hν
  omega

private theorem child_small_corrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (E : FlagChartExtension D) (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g E).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g E).denominator t w * y t‖ ≤ 1 / 4 := by
  have hslot : κ.slot * (∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    calc
      κ.slot * (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤
          κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by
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
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * (2 * κ.slot) := by
      have hcoeff : ‖fastThetaCoeff g c s.1‖ ≤
          ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
        fin_cases c
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      rw [norm_mul]
      calc
        ‖fastThetaCoeff g c s.1‖ * ‖y (e s)‖ ≤
            ‖fastThetaCoeff g c s.1‖ * (2 * κ.slot) :=
          mul_le_mul_of_nonneg_left (hy (e s)) (norm_nonneg _)
        _ ≤ (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * (2 * κ.slot) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by norm_num) (le_of_lt κ.slot_pos))
    rw [hreindex]
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g,
            ((‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * (2 * κ.slot)) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = (2 * κ.slot) * ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ 1 / 4 := by
          calc
            (2 * κ.slot) * ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) =
              2 * (κ.slot * ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by ring
            _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hslot (by norm_num)
            _ = 1 / 4 := by norm_num
  constructor
  · simpa [fastPoleRatio] using hbound 0
  · simpa [fastPoleRatio, otherMixedClock] using hbound 1

/-- The correction coefficients of either clock sum to at most `1 / (8 κ.slot)`. -/
private theorem child_small_theta_sum_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (c : Fin 2) :
    ∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
      1 / (8 * κ.slot) := by
  have hreindex : ∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ :=
    (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
  have hle : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    apply Finset.sum_le_sum
    intro s _
    fin_cases c
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hT : κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
      ≤ 1 / 8 :=
    calc κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
        ≤ κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) κ.slot_pos.le
      _ ≤ 1 / 8 := κ.slot_small
  rw [hreindex]
  refine le_trans hle ?_
  rw [le_div_iff₀ (mul_pos (by norm_num) κ.slot_pos)]
  nlinarith [hT]

/-- With the inverse slot fixed, the retained ratio moves relatively by at most the slot motion over the slot radius. -/
private theorem child_small_ratio_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot)
    (hinv : z (fastPoleRatio g (fastExtension D)).inverseSlot =
      y (fastPoleRatio g (fastExtension D)).inverseSlot)
    (hreg : (fastPoleRatio g (fastExtension D)).Regular (y, w)) :
    (fastPoleRatio g (fastExtension D)).Regular (z, w) ∧
      ‖(fastPoleRatio g (fastExtension D)).value (z, w) -
        (fastPoleRatio g (fastExtension D)).value (y, w)‖ ≤
      ‖(fastPoleRatio g (fastExtension D)).value (y, w)‖ * ‖z - y‖ / κ.slot := by
  have hN := child_small_corrections_small g κ (fastExtension D) y hy w
  have hZ := child_small_corrections_small g κ (fastExtension D) z hz w
  have hsumN : ∑ t, ‖(fastPoleRatio g (fastExtension D)).numerator t w‖ ≤ 1 / (8 * κ.slot) := by
    simpa [fastPoleRatio] using child_small_theta_sum_le g κ 0
  have hsumD : ∑ t, ‖(fastPoleRatio g (fastExtension D)).denominator t w‖ ≤ 1 / (8 * κ.slot) := by
    simpa [fastPoleRatio, otherMixedClock] using child_small_theta_sum_le g κ 1
  exact child_ratioMotion_abstract (fastPoleRatio g (fastExtension D)) κ.slot κ.slot_pos y z w
    hN.1 hN.2 hZ.1 hZ.2 hsumN hsumD hinv hreg

/-- On the doubled chart ball the ratio unit is at least `A₀/A₁ e^{-3B}`. -/
private theorem child_small_ratioUnit_lower_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hreal : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    have h0' := (Complex.abs_re_le_norm _).trans hB0
    have h1' := (Complex.abs_re_le_norm _).trans hB1
    have hk' := (Complex.abs_re_le_norm _).trans hBk
    have h0lo : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re :=
      (abs_le.mp h0').1
    have h1hi : ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
      (abs_le.mp h1').2
    have hkhi : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
      (abs_le.mp hk').2
    simp only [Complex.sub_re]
    linarith [h0lo, h1hi, hkhi]
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  gcongr

private theorem child_small_factors_ne {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (hz : ∀ t, ‖z.1 t‖ ≤ 2 * κ.slot)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖) :
    g.ratioUnit (fastExtension D) z.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.2 * z.1 t ≠ 0 := by
  have hcorr := child_small_corrections_small g κ (fastExtension D) z.1 hz z.2
  have hne : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → (1 : ℂ) + s ≠ 0 := by
    intro s hs h0
    have : s = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hs
    norm_num at hs
  have hunit : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  exact ⟨mul_ne_zero hunit (hne _ hcorr.1), hne _ hcorr.2⟩

/-- At a band point whose slots lie in twice the slot polydisc, before the retirement node, the retained ratio is at
least `3/5` of the ratio unit times the ratio node's scale. -/
private theorem child_small_ratio_norm_lower {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.retirementNode.val) (x : ComplexSpace (n + k))
    (hslot : ∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t‖ ≤ 2 * κ.slot) :
    3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
        ‖flagScales (fastExtension D) x g.ratioNode‖ ≤
      ‖(fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y := B.pointAt j x with hy
  obtain ⟨hN, hDn⟩ := child_small_corrections_small g κ (fastExtension D) y.1 hslot y.2
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val :=
      child_small_inverse_slot_firstIndex g ν hν
    unfold FlagPresentation.Early
    omega
  have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [hy, FlagPresentation.pointAt, hlate]
  have hZ := smallPreChart_inverse_mul_scale g ν hν x
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hyZ : y.1 Q.inverseSlot * Z = 1 := by rw [hyinv]; exact hZ
  have hN1 : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD2 : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD1 : 3 / 4 ≤ ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.denominator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hval : ‖Q.value y‖ = ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ /
      ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have hinv : y.1 Q.inverseSlot = Z⁻¹ := eq_inv_of_mul_eq_one_left hyZ
    show ‖Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))‖ = _
    rw [hinv, norm_div, norm_mul, norm_mul, norm_inv]
    field_simp
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by linarith
  have hy2 : y.2 = complexOrdinaryPart x := by simp [hy, FlagPresentation.pointAt]
  have hunitEq : Q.unit y.2 = g.ratioUnit (fastExtension D) (complexOrdinaryPart x) := by
    rw [hy2]; rfl
  show 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * ‖Z‖ ≤ ‖Q.value y‖
  rw [hval, le_div_iff₀ hDpos, hunitEq]
  have hU0 : 0 ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := norm_nonneg _
  have hZn : 0 ≤ ‖Z‖ := norm_nonneg _
  have h1 : 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * ‖Z‖ *
      ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤
      3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * ‖Z‖ * (5 / 4) := by gcongr
  have h2 : ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * (3 / 4) * ‖Z‖ ≤
      ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
        ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ := by gcongr
  nlinarith

/-- The inverse ratio is the reciprocal of the retained ratio. -/
private theorem child_small_inverseRatio_eq_inv {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g (fastExtension D) y = ((fastPoleRatio g (fastExtension D)).value y)⁻¹ := by
  simp only [smallInverseRatio, RationalPoleRatio.value, fastPoleRatio, inv_div]

private theorem child_small_retainedRadius_bounds (S : MixedSpec) :
    0 < mixedRetainedRadius S ∧ mixedRetainedRadius S ≤ 1 / 4 := by
  have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    positivity
  unfold mixedRetainedRadius
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- The inverse-ratio radius of the retained sector is positive, at most `1/32`, and `8 (1 + σ)` times it is the
retained radius. -/
private theorem child_small_poleInverseRadius_bounds (S : MixedSpec) (ν : ℝ) :
    0 < smallPoleInverseRadius S ν ∧ smallPoleInverseRadius S ν ≤ 1 / 32 ∧
      8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * smallPoleInverseRadius S ν = mixedRetainedRadius S := by
  obtain ⟨hR0, hR1⟩ := child_small_retainedRadius_bounds S
  have hσ : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  unfold smallPoleInverseRadius
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · field_simp

/-- The sector of the retained ratio is the same for a complex number and its reciprocal. -/
private theorem child_small_sector_inv {c : ℂ} {θ : ℝ} (hc : c ≠ 0) (h : -(θ * ‖c‖) ≤ c.re) :
    -(θ * ‖c⁻¹‖) ≤ (c⁻¹).re := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Complex.inv_re, norm_inv, Complex.normSq_eq_norm_sq]
  rw [div_eq_mul_inv, show -(θ * ‖c‖⁻¹) = -(θ * ‖c‖) * (‖c‖ ^ 2)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem child_fastBin_frac_mul_le (c A : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) : c / (A + 1) * A ≤ c := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

private theorem child_smallBin_true_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k))
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (harg : ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
      ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ κ.slot / 2) :
    (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  have hr := κ.slot_pos
  have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, norm_zero]; positivity
    · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
      rw [h1]; exact harg t he
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hunit := child_small_ratioUnit_lower_ball g κ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hxb2)
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := by
    have := κ.cutoff_small
    have := κ.cutoff_pos
    linarith
  have h2 : (B.pointAt j x).2 = complexOrdinaryPart x := by simp [FlagPresentation.pointAt]
  have hfloor' : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (B.pointAt j x).2‖ := by rw [h2]; exact hfloor
  have hfac := child_small_factors_ne g κ (B.pointAt j x) (fun t => (hslot t).trans (by linarith)) hfloor'
  refine ⟨by rw [h2]; exact hxo, by rw [h2]; exact κ.coefficient_cover _ hxb2,
    fun t => lt_of_le_of_lt (hslot t) (by linarith), hfac.1, hfac.2, ?_, hfloor'⟩
  intro hs
  cases hs

/-- Before the bin node, a point whose ordinary part lies in the ordinary domain and in the `3/2` chart ball, in the
bin, with small late arguments, at which the retained ratio is at least `2/(3 r)` (`r` the inverse-ratio radius), in the
sector `Re ≥ -(9/32) ‖·‖` and `δ`-separated, lies in the room of the bin. Source: `08-mixed.tex:529–570,646–675`. -/
private theorem child_smallBin_false_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν)
    (p : ℤ) (j : ℕ) (hjk : j ≤ g.retirementNode.val) (x : ComplexSpace (n + k)) (δ : ℝ) (hδ : 0 < δ)
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (harg : ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
      ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ κ.slot / 2)
    (hC2 : 2 ≤ 3 * smallPoleInverseRadius S ν * ‖(fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖)
    (hsec : -(5 / 16 * ‖(fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖) ≤
      ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)).re)
    (hsep : (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) δ) :
    (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set c : ℂ := Q.value (B.pointAt j x) with hc
  have hT := child_smallBin_true_room g G κ ν hν p j x hxo hxb harg
  obtain ⟨hOrd, hCoef, hSlots, hnum, hden, -, hfloor⟩ := hT
  obtain ⟨hsPIR0, hsPIR1, hsPIReq⟩ := child_small_poleInverseRadius_bounds S ν
  obtain ⟨hR0, hR1⟩ := child_small_retainedRadius_bounds S
  have hσ0 : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  have hD1 : (1 : ℝ) ≤ mixedRateDenominator S := by exact_mod_cast I.costs.denominator_positive
  have hslot2 : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).le.trans (by linarith [κ.slot_pos])
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val :=
      child_small_inverse_slot_firstIndex g ν hν
    have := g.ratio_lt_retirement
    unfold FlagPresentation.Early
    omega
  have hyinv : (B.pointAt j x).1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [FlagPresentation.pointAt, hlate]
  have hinv0 : (B.pointAt j x).1 Q.inverseSlot ≠ 0 := by
    rw [hyinv]
    exact left_ne_zero_of_mul_eq_one (smallPreChart_inverse_mul_scale g ν hν x)
  have hcbig : 2 / (3 * smallPoleInverseRadius S ν) ≤ ‖c‖ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcbig
    have : 0 < 2 / (3 * smallPoleInverseRadius S ν) := by positivity
    linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hball2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb)
  have hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    have hlow := child_small_ratio_norm_lower g κ ν hν j hjk x hslot2
    have hunit := child_small_ratioUnit_lower_ball g κ (complexOrdinaryPart x) hball2
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
      κ.cutoff_small.trans hunit
    have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by gcongr
      _ ≤ ‖c‖ := hlow
  set hz : ℂ := smallInverseRatio g (fastExtension D) (B.pointAt j x) with hhzdef
  have hhz : hz = c⁻¹ := child_small_inverseRatio_eq_inv g (B.pointAt j x)
  have hhzn : ‖hz‖ = ‖c‖⁻¹ := by rw [hhz, norm_inv]
  have hhzpos : 0 < ‖hz‖ := by rw [hhzn]; positivity
  have hhz_le : ‖hz‖ ≤ 3 / 2 * smallPoleInverseRadius S ν := by
    rw [hhzn]
    calc ‖c‖⁻¹ ≤ (2 / (3 * smallPoleInverseRadius S ν))⁻¹ := inv_anti₀ (by positivity) hcbig
      _ = 3 / 2 * smallPoleInverseRadius S ν := by rw [inv_div]; ring
  have hhz_sec : -(5 / 16 * ‖hz‖) ≤ hz.re := by
    rw [hhz]
    exact child_small_sector_inv hc0 hsec
  have hbudget : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖hz‖ < mixedRateDenominator S := by
    have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
    have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hcut : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
      simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (show 0 ≤ κ.cutoff * (2 : ℝ) ^ p by positivity [κ.cutoff_pos])
      linarith
    have hmain : 4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖hz‖ ≤ 1 / 4 := by
      rw [hhzn, ← div_eq_mul_inv, div_le_iff₀ hcpos]
      rw [hp2] at hcLower
      have hcp := κ.cutoff_pos
      nlinarith
    have h1 : 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖ ≤ 1 / 4 := by
      calc 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖
          ≤ 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * (3 / 2 * smallPoleInverseRadius S ν) := by gcongr
        _ = 3 / 4 * mixedRetainedRadius S := by rw [← hsPIReq]; ring
        _ ≤ 1 / 4 := by nlinarith
    have h4 : 0 ≤ 4 * ‖hz‖ := by positivity
    nlinarith
  refine ⟨hOrd, hCoef, hSlots, hnum, hden, fun _ => ⟨hinv0, ?_, ?_, hbudget, ⟨δ, hδ, hsep⟩⟩, hfloor⟩
  · have : 3 / 2 * smallPoleInverseRadius S ν < mixedRetainedRadius S := by
      rw [← hsPIReq]; nlinarith
    linarith
  · nlinarith


set_option maxHeartbeats 8000000 in
theorem smallBinChildBall_core {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    let pres := fun (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) =>
      (smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν st p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν st p)
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν st p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν st p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν st p));
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 0).val < j → j < g.retirementNode.val + 1 →
      ∃ (Np : ℕ) (ρ C₀ ε₀ e₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
        ∀ (p : ℤ), ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x₀ ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j →
            complexOrdinaryPart x₀ ∈ κ.box →
            (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
            (j ≤ g.ratioNode.val → (fastPoleRatio g (fastExtension D)).Regular ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀) ∧
              poleRatioSector (smallPoleInverseRadius S ν) ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)‖ ≤ W ∧
              ∃ delta' : ℝ, 0 < delta' ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) delta' ∧
              smallDetuning ν hν j x₀ ≤ e₀ * delta') →
            (∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t → ‖(smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤ e₀) →
            (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t → ‖(smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x₀‖ ≤ W) →
            ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            x ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain (j + 1) := by
  classical
  dsimp only []
  intro ν hν j hj hlead hret
  set P := smallBasePres g (fastChartData A) ν hν with hP
  set Q := fastPoleRatio g (fastExtension D) with hQ
  obtain ⟨Ca, _Ka, _κa, _ca, hCa, _hKa, _hκa, _hca, hmotA⟩ := smallPoint_motion g κ ν hν
  obtain ⟨Cb, κ₄, hCb, hκ₄, hmotB⟩ := smallBin_lateArgument_relative_motion g κ ν hν
  obtain ⟨Cc, κ₅, ε₁, hCc, hκ₅, hε₁, hmotC⟩ := smallRatio_relative_motion g κ ν hν
  have hslot := κ.slot_pos
  set Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1 with hMf
  have hMf1 : (1 : ℝ) ≤ Mf := by
    have : (0 : ℝ) ≤ (mixedRetainedLatticeBound S ν : ℝ) := Nat.cast_nonneg _
    linarith
  have hMf0 : 0 < Mf := lt_of_lt_of_le one_pos hMf1
  set card : ℝ := (P.count : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  set e₀ : ℝ := κ.slot / 4 with he₀
  have he₀pos : 0 < e₀ := by positivity
  have he₀slot : e₀ ≤ κ.slot / 4 := le_rfl
  set K4 : ℝ := κ₄ * card * e₀ with hK4
  have hK40 : 0 ≤ K4 := by positivity
  let Np₁ : ℕ := 1
  let ρ₁ : ℝ := min 1 (κ.slot / (64 * Mf))
  have hρ₁ : 0 < ρ₁ := lt_min one_pos (by positivity)
  have hρ₁1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ₁slot : ρ₁ ≤ κ.slot / (64 * Mf) := min_le_right _ _
  set Np : ℕ := Np₁ + 1 with hNp
  set ρ : ℝ := min (ρ₁ / (8 * 4 ^ Np₁)) (1 / (8 * Mf)) with hρdef
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρa : ρ ≤ ρ₁ / (8 * 4 ^ Np₁) := min_le_left _ _
  have hρb : ρ ≤ 1 / (8 * Mf) := min_le_right _ _
  have h4pow : (1 : ℝ) ≤ 4 ^ Np₁ := one_le_pow₀ (by norm_num)
  have hρρ₁ : ρ ≤ ρ₁ := hρa.trans (div_le_self hρ₁.le (by nlinarith))
  have hρ1 : ρ ≤ 1 := hρρ₁.trans hρ₁1
  set C₀ : ℝ := max (max Ca Cb) Cc with hC₀
  have hC₀1 : 1 ≤ C₀ := le_trans hCa (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCaC : Ca ≤ C₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCbC : Cb ≤ C₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCcC : Cc ≤ C₀ := le_max_right _ _
  set a2 : ℝ := (κ.slot / 4) / (K4 + 1) with ha2
  set a3 : ℝ := (ρ₁ / (8 * 4 ^ Np₁)) / (K4 + 1) with ha3
  set a5 : ℝ := (1 / 64) / (κ₅ + 1) with ha5
  set a6 : ℝ := (1 / (2 * Mf)) / (κ₅ + 1) with ha6
  set a7 : ℝ := (1 / (32 * Mf)) / (K4 + 1) with ha7
  set ε₀ : ℝ := min (min 1 ε₁) (min a2 (min a3 (min a5 (min a6 a7)))) with hε₀
  have hε₀pos : 0 < ε₀ := by
    refine lt_min (lt_min one_pos hε₁) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hε₀1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀ε₁ : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀a2 : ε₀ ≤ a2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀a3 : ε₀ ≤ a3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀a5 : ε₀ ≤ a5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀a6 : ε₀ ≤ a6 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀a7 : ε₀ ≤ a7 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  -- the products that the motions need
  have hK2 : ε₀ * K4 ≤ κ.slot / 4 :=
    (mul_le_mul_of_nonneg_right hε₀a2 hK40).trans (child_fastBin_frac_mul_le _ _ (by positivity) hK40)
  have hK3 : ε₀ * K4 ≤ ρ₁ / (8 * 4 ^ Np₁) :=
    (mul_le_mul_of_nonneg_right hε₀a3 hK40).trans (child_fastBin_frac_mul_le _ _ (by positivity) hK40)
  have hK5 : ε₀ * κ₅ ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_right hε₀a5 hκ₅).trans (child_fastBin_frac_mul_le _ _ (by positivity) hκ₅)
  have hK6 : ε₀ * κ₅ ≤ 1 / (2 * Mf) :=
    (mul_le_mul_of_nonneg_right hε₀a6 hκ₅).trans (child_fastBin_frac_mul_le _ _ (by positivity) hκ₅)
  have hK7 : ε₀ * K4 ≤ 1 / (32 * Mf) :=
    (mul_le_mul_of_nonneg_right hε₀a7 hK40).trans (child_fastBin_frac_mul_le _ _ (by positivity) hK40)
  refine ⟨Np, ρ, C₀, ε₀, e₀, hρpos, hρ1, hC₀1, hε₀pos, he₀pos, ?_⟩
  intro p x₀ W δ hW hδ hδ1 hx₀ hbox hsc hpole hlate hcur hshift x hx hbin
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hx₀b : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hbox)
  -- the scale of the ball
  set ε : ℝ := ε₀ * δ ^ Np / (C₀ * W) ^ Np with hεdef
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hεpos : 0 < ε := by positivity
  set τ : ℝ := (δ / W) ^ Np with hτ
  have hδW0 : 0 < δ / W := div_pos hδ hW0
  have hδW1 : δ / W ≤ 1 := (div_le_one hW0).mpr (hδ1.trans hW)
  have hτδW : τ ≤ δ / W := pow_le_of_le_one hδW0.le hδW1 (by omega)
  have hτW : τ * W ≤ δ := by
    calc τ * W ≤ δ / W * W := mul_le_mul_of_nonneg_right hτδW hW0.le
      _ = δ := by field_simp
  have hτδ : τ ≤ δ := hτδW.trans (div_le_self hδ.le hW)
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := hτδ.trans hδ1
  have hτ₁ : τ ≤ (δ / W) ^ Np₁ := pow_le_pow_of_le_one hδW0.le hδW1 (by omega)
  have hετ : ε ≤ ε₀ * τ := by
    rw [hεdef, hτ, div_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε₀pos.le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hW0.le (le_mul_of_one_le_left hW0.le hC₀1) _)
  have hεε₀ : ε ≤ ε₀ := hετ.trans (mul_le_of_le_one_right hε₀pos.le hτ1)
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hclose0 : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
    have hd : dist x x₀ < poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ := hx
    rw [dist_eq_norm] at hd
    have hr : poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ = ε / (C₀ * W) ^ (m + 1) := by
      simp only [poleCauchyRadius, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [hεdef, div_div, ← pow_add]
      congr 2
      ring
    rwa [hr] at hd
  have hclose : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ → ‖x - x₀‖ < ε / (C' * W) ^ (m + 1) := by
    intro C' hC' hC'C
    refine lt_of_lt_of_le hclose0 ?_
    exact div_le_div_of_nonneg_left hεpos.le (pow_pos (by nlinarith) _)
      (pow_le_pow_left₀ (by nlinarith) (mul_le_mul_of_nonneg_right hC'C hW0.le) _)
  -- the ordinary part
  have hscRe : ∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ W :=
    fun l hl => (Complex.abs_re_le_norm _).trans (hsc l hl)
  obtain ⟨hxo, hxb, -⟩ := hmotA j W W ε hW hW0.le hεpos hε1 x₀ x hx₀b hsc hscRe (hclose Ca hCa hCaC)
  -- the late arguments
  have hlateSum : ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) ≤ card * e₀ := by
    calc ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) ≤ ∑ _t' : Fin P.count, e₀ := by
          refine Finset.sum_le_sum fun t' _ => ?_
          split_ifs with ht'
          · exact he₀pos.le
          · exact hlate t' ht'
      _ = card * e₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmoveB : ∀ t, ¬ P.Early j t → ‖P.argument t x - P.argument t x₀‖ ≤ ε₀ * τ * K4 := by
    intro t ht
    calc ‖P.argument t x - P.argument t x₀‖
        ≤ ε * κ₄ * ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) :=
          hmotB j W ε hW hεpos hε1 x₀ x hx₀b hsc (hclose Cb hCb hCbC) t ht
      _ ≤ ε * κ₄ * (card * e₀) := by gcongr
      _ = ε * K4 := by rw [hK4]; ring
      _ ≤ ε₀ * τ * K4 := mul_le_mul_of_nonneg_right hετ hK40
  have hmoveB' : ε₀ * τ * K4 ≤ κ.slot / 4 := by
    calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
      _ ≤ (κ.slot / 4) * 1 := mul_le_mul hK2 hτ1 hτ0 (by positivity)
      _ = κ.slot / 4 := mul_one _
  have hargx : ∀ t, ¬ P.Early j t → ‖P.argument t x‖ ≤ κ.slot / 2 := by
    intro t ht
    have h1 := norm_le_norm_add_norm_sub' (P.argument t x) (P.argument t x₀)
    have h2 := hmoveB t ht
    have h3 := hlate t ht
    linarith
  -- the current arguments at the ball point
  have hcurx : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ₁ * (δ / 2 / (2 * W)) ^ Np₁ / 4 := by
    intro t ht
    have hnot : ¬ P.Early j t := (by unfold FlagPresentation.Early FlagPresentation.Current at *; omega)
    have h1 := norm_le_norm_add_norm_sub' (P.argument t x) (P.argument t x₀)
    have h2 := hmoveB t hnot
    have h3 := hcur t ht
    have hrw : δ / 2 / (2 * W) = (δ / W) / 4 := by field_simp; ring
    rw [hrw, div_pow]
    set τ₁ : ℝ := (δ / W) ^ Np₁ with hτ₁def
    have hτ₁0 : 0 ≤ τ₁ := by positivity
    have hA : ρ * τ / 4 ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 := by gcongr
    have hB : ε₀ * τ * K4 ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ := by
      calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
        _ ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ := mul_le_mul hK3 hτ₁ hτ0 (by positivity)
    have hC : ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 + ρ₁ / (8 * 4 ^ Np₁) * τ₁ ≤ ρ₁ * (τ₁ / 4 ^ Np₁) / 4 := by
      have h4 : (0 : ℝ) < 4 ^ Np₁ := by positivity
      set u : ℝ := ρ₁ * τ₁ / 4 ^ Np₁ with hu
      have hu0 : 0 ≤ u := by positivity
      have e1 : ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 + ρ₁ / (8 * 4 ^ Np₁) * τ₁ = (5 / 32) * u := by
        rw [hu]; field_simp; ring
      have e2 : ρ₁ * (τ₁ / 4 ^ Np₁) / 4 = (1 / 4) * u := by
        rw [hu]; field_simp
      rw [e1, e2]
      nlinarith
    linarith
  -- the retained ratio at the ball point
  have hpolex : j ≤ g.ratioNode.val →
      5 / 2 ≤ 3 * smallPoleInverseRadius S ν * ‖Q.value (P.pointAt j x)‖ ∧
      -(9 / 32 * ‖Q.value (P.pointAt j x)‖) ≤ (Q.value (P.pointAt j x)).re ∧
      (smallPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ / 2) ∧
      ‖Q.value (P.pointAt j x)‖ ≤ 2 * W := by
    intro hjk
    obtain ⟨-, hsec₀, hsep₀, hCW₀, -⟩ := hpole hjk
    obtain ⟨hc₀ne, hc₀inv, hc₀re⟩ := hsec₀
    obtain ⟨hsPIR0, -, -⟩ := child_small_poleInverseRadius_bounds S ν
    have hslot₀ : ∀ t, ‖(P.pointAt j x₀).1 t‖ ≤ κ.slot := by
      intro t
      by_cases he : P.Early j t
      · have h0 : (P.pointAt j x₀).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]; exact hslot.le
      · have h1 : (P.pointAt j x₀).1 t = P.argument t x₀ := by simp [FlagPresentation.pointAt, he]
        rw [h1]; linarith [hlate t he]
    have hΔ := hmotC j W ε (by omega) hW hεpos (hεε₀.trans hε₀ε₁) x₀ x hbox hsc hslot₀ (hclose Cc hCc hCcC)
    set c₀ := Q.value (P.pointAt j x₀) with hc₀
    set c := Q.value (P.pointAt j x) with hc
    have hc₀pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀ne
    have hc₀big : 1 ≤ smallPoleInverseRadius S ν * ‖c₀‖ := by
      rw [norm_inv] at hc₀inv
      rw [inv_le_iff_one_le_mul₀ hc₀pos] at hc₀inv
      linarith
    have hq4 : -(1 / 4 * ‖c₀‖) ≤ c₀.re := by
      have hinv0 : c₀⁻¹ ≠ 0 := inv_ne_zero hc₀ne
      have h' : -(1 / 4 * ‖c₀⁻¹‖) ≤ (c₀⁻¹).re := by linarith
      have := child_small_sector_inv hinv0 h'
      rwa [inv_inv] at this
    have hεκ : ε * κ₅ ≤ 1 / 64 := (mul_le_mul_of_nonneg_right hεε₀ hκ₅).trans hK5
    have hΔ1 : ‖c - c₀‖ ≤ ‖c₀‖ / 64 := by
      calc ‖c - c₀‖ ≤ ε * κ₅ * ‖c₀‖ := hΔ
        _ ≤ 1 / 64 * ‖c₀‖ := mul_le_mul_of_nonneg_right hεκ (norm_nonneg _)
        _ = ‖c₀‖ / 64 := by ring
    have hΔ2 : Mf * ‖c - c₀‖ ≤ δ / 2 := by
      have hεκW : ε * κ₅ * ‖c₀‖ ≤ ε₀ * κ₅ * δ := by
        calc ε * κ₅ * ‖c₀‖ ≤ ε₀ * τ * κ₅ * W :=
              mul_le_mul (mul_le_mul_of_nonneg_right hετ hκ₅) hCW₀ (norm_nonneg _) (by positivity)
          _ = ε₀ * κ₅ * (τ * W) := by ring
          _ ≤ ε₀ * κ₅ * δ := mul_le_mul_of_nonneg_left hτW (by positivity)
      calc Mf * ‖c - c₀‖ ≤ Mf * (ε₀ * κ₅ * δ) := mul_le_mul_of_nonneg_left (hΔ.trans hεκW) hMf0.le
        _ = (ε₀ * κ₅) * Mf * δ := by ring
        _ ≤ (1 / (2 * Mf)) * Mf * δ := by gcongr
        _ = δ / 2 := by field_simp
    have hcn : ‖c₀‖ - ‖c₀‖ / 64 ≤ ‖c‖ := by
      have := norm_sub_norm_le c₀ c
      rw [norm_sub_rev] at this
      linarith
    have hcn' : ‖c‖ ≤ ‖c₀‖ + ‖c₀‖ / 64 := by
      have := norm_sub_norm_le c c₀
      linarith
    have hre : c₀.re - ‖c - c₀‖ ≤ c.re := by
      have h1 := Complex.abs_re_le_norm (c - c₀)
      rw [Complex.sub_re] at h1
      have h2 := neg_abs_le (c.re - c₀.re)
      linarith
    refine ⟨?_, ?_, ?_, by linarith⟩
    · have : smallPoleInverseRadius S ν * (‖c₀‖ - ‖c₀‖ / 64) ≤ smallPoleInverseRadius S ν * ‖c‖ :=
        mul_le_mul_of_nonneg_left hcn hsPIR0.le
      nlinarith
    · nlinarith [norm_nonneg c₀]
    · intro i q
      have h0 := hsep₀ i q
      have hmul : ((smallPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) + 1
        have : i.val < mixedRetainedLatticeBound S ν := i.isLt
        have : (i.val : ℝ) ≤ mixedRetainedLatticeBound S ν := by exact_mod_cast this.le
        linarith
      have hmul0 : 0 ≤ (smallPoleLattices S ν).multiple i := ((smallPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((smallPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c₀ - Lq = (mu * c - Lq) - mu * (c - c₀) := by ring
      have htri := norm_sub_le (mu * c - Lq) (mu * (c - c₀))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (c - c₀)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hΔ2
      linarith
  refine ⟨hxo, ?_⟩
  show P.pointAt (j + 1) x ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν
    (bandStage g.ratioNode j) p
  have harg1 : ∀ t, ¬ P.Early (j + 1) t → ‖P.argument t x‖ ≤ κ.slot / 2 := by
    intro t ht
    apply hargx t
    unfold FlagPresentation.Early at *
    omega
  by_cases hratio : g.ratioNode.val < j
  · have hband : bandStage g.ratioNode j = true := by
      simpa [bandStage, decide_eq_true_iff] using hratio
    rw [hband]
    exact child_smallBin_true_room g G κ ν hν p (j + 1) x hxo hxb harg1
  · have hjk : j ≤ g.ratioNode.val := Nat.le_of_not_lt hratio
    have hband : bandStage g.ratioNode j = false := by
      simp only [bandStage]
      exact decide_eq_false hratio
    rw [hband]
    have hjret : j + 1 ≤ g.retirementNode.val := by
      have := g.ratio_lt_retirement
      omega
    have hslots (i : ℕ) (hi : j ≤ i) : ∀ t, ‖(P.pointAt i x).1 t‖ ≤ 2 * κ.slot := by
      intro t
      by_cases ht : P.Early i t
      · simp [FlagPresentation.pointAt, ht]; positivity
      · have hnot : ¬ P.Early j t := by unfold FlagPresentation.Early at *; omega
        have h := hargx t hnot
        simpa only [FlagPresentation.pointAt, ht, if_false] using h.trans (by linarith)
    have hinv (i : ℕ) (hi : i ≤ g.retirementNode.val) :
        (P.pointAt i x).1 Q.inverseSlot = P.argument Q.inverseSlot x := by
      have hfirst := smallPreChart_pole_inverse_first g ν hν
      have hnot : ¬ P.Early i Q.inverseSlot := by
        unfold FlagPresentation.Early
        dsimp [P, Q]
        omega
      simp [FlagPresentation.pointAt, hnot]
    have hinvne : (P.pointAt j x).1 Q.inverseSlot ≠ 0 := by
      rw [hinv j (by omega)]
      exact left_ne_zero_of_mul_eq_one (smallPreChart_inverse_mul_scale g ν hν x)
    have hreg : Q.Regular (P.pointAt j x) := by
      refine ⟨hinvne, ?_⟩
      have hh := (child_small_corrections_small g κ (fastExtension D) (P.pointAt j x).1
        (hslots j le_rfl) (complexOrdinaryPart x)).2
      intro hz
      change 1 + ∑ t, Q.denominator t (complexOrdinaryPart x) * (P.pointAt j x).1 t = 0 at hz
      have hz' : ∑ t, Q.denominator t (complexOrdinaryPart x) * (P.pointAt j x).1 t = -1 := by
        linear_combination hz
      rw [hz', norm_neg, norm_one] at hh
      norm_num at hh
    have hmotion := child_small_ratio_motion g κ (P.pointAt j x).1 (P.pointAt (j + 1) x).1
      (complexOrdinaryPart x) (hslots j le_rfl) (hslots (j + 1) (by omega))
      ((hinv (j + 1) hjret).trans (hinv j (by omega)).symm) hreg
    have hslotsDiff : ‖(P.pointAt (j + 1) x).1 - (P.pointAt j x).1‖ ≤ ρ₁ * (δ / W) / 16 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
      by_cases he : P.Early j t
      · have he1 : P.Early (j + 1) t := by unfold FlagPresentation.Early at *; omega
        simp [FlagPresentation.pointAt, he, he1]; positivity
      · by_cases he1 : P.Early (j + 1) t
        · have hcurrent : P.Current j t := by
            unfold FlagPresentation.Early FlagPresentation.Current at *
            omega
          have hh := hcurx t hcurrent
          simp only [Pi.sub_apply, FlagPresentation.pointAt, he, he1, if_true, if_false, zero_sub, norm_neg]
          calc ‖P.argument t x‖ ≤ ρ₁ * (δ / 2 / (2 * W)) ^ Np₁ / 4 := hh
            _ = ρ₁ * (δ / W) / 16 := by dsimp [Np₁]; field_simp; ring
        · simp [FlagPresentation.pointAt, he, he1]; positivity
    let c := Q.value (P.pointAt j x)
    let c1 := Q.value (P.pointAt (j + 1) x)
    obtain ⟨hsize, hsecx, hsepx, hnormx⟩ := hpolex hjk
    have hmove : ‖c1 - c‖ ≤ δ / (128 * Mf) := by
      calc ‖c1 - c‖ ≤ ‖c‖ * ‖(P.pointAt (j + 1) x).1 - (P.pointAt j x).1‖ / κ.slot := hmotion.2
        _ ≤ (2 * W) * (ρ₁ * (δ / W) / 16) / κ.slot :=
          div_le_div_of_nonneg_right (mul_le_mul hnormx hslotsDiff (norm_nonneg _) (by positivity)) hslot.le
        _ = ρ₁ * δ / (8 * κ.slot) := by field_simp; ring
        _ ≤ (κ.slot / (64 * Mf)) * δ / (8 * κ.slot) := by gcongr
        _ = δ / (512 * Mf) := by field_simp; ring
        _ ≤ δ / (128 * Mf) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
    have hmove1 : ‖c1 - c‖ ≤ 1 / 128 := by
      have : δ / (128 * Mf) ≤ 1 / 128 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact hmove.trans this
    have hnormLow : ‖c‖ - ‖c1 - c‖ ≤ ‖c1‖ := by
      have := norm_sub_norm_le c c1
      rw [norm_sub_rev] at this
      linarith
    have hre : c.re - ‖c1 - c‖ ≤ c1.re := by
      have hh := Complex.abs_re_le_norm (c1 - c)
      rw [Complex.sub_re] at hh
      linarith [neg_abs_le (c1.re - c.re)]
    obtain ⟨hr0, hr1, -⟩ := child_small_poleInverseRadius_bounds S ν
    have hlarge : 1 ≤ ‖c‖ := by
      change 5 / 2 ≤ 3 * smallPoleInverseRadius S ν * ‖c‖ at hsize
      nlinarith [mul_le_mul_of_nonneg_right hr1 (norm_nonneg c)]
    have hsize1 : 2 ≤ 3 * smallPoleInverseRadius S ν * ‖c1‖ := by
      have hh := mul_le_mul_of_nonneg_left hnormLow hr0.le
      have hm := mul_le_mul hr1 hmove1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 32)
      nlinarith
    have hsec1 : -(5 / 16 * ‖c1‖) ≤ c1.re := by
      change -(9 / 32 * ‖c‖) ≤ c.re at hsecx
      linarith
    have hsep1 : (smallPoleLattices S ν).Separated c1 (δ / 4) := by
      intro i q
      have h0 := hsepx i q
      have hmul : (smallPoleLattices S ν).multiple i ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) + 1
        have hh : (i.val : ℝ) ≤ mixedRetainedLatticeBound S ν := by exact_mod_cast i.isLt.le
        linarith
      have hmul0 := ((smallPoleLattices S ν).multiple_positive i).le
      have hΔ : (smallPoleLattices S ν).multiple i * ‖c1 - c‖ ≤ δ / 4 := by
        calc _ ≤ Mf * (δ / (128 * Mf)) := mul_le_mul hmul hmove (norm_nonneg _) hMf0.le
          _ = δ / 128 := by field_simp
          _ ≤ δ / 4 := by linarith
      set Lq : ℂ := (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((smallPoleLattices S ν).multiple i : ℂ)
      have hid : mu * c - Lq = (mu * c1 - Lq) - mu * (c1 - c) := by ring
      have ht := norm_sub_le (mu * c1 - Lq) (mu * (c1 - c))
      rw [← hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0] at ht
      linarith
    exact child_smallBin_false_room g G I κ ν hν p (j + 1) hjret x (δ / 4) (by positivity)
      hxo hxb hbin harg1 hsize1 hsec1 hsep1

end Hilbert16.MixedLayers
