import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A complex number within `1/4` of one is nonzero. -/
private theorem ratioMotion_close_ne_zero {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : N ≠ 0 := by
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at h
  norm_num at h

/-- A complex number within `1/4` of one has norm at most `5/4`. -/
private theorem ratioMotion_close_upper {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : ‖N‖ ≤ 5 / 4 := by
  have h' := norm_sub_norm_le N 1
  rw [norm_one] at h'
  linarith

/-- A complex number within `1/4` of one has norm at least `3/4`. -/
private theorem ratioMotion_close_lower {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : 3 / 4 ≤ ‖N‖ := by
  have h' := norm_sub_norm_le (1 : ℂ) N
  rw [norm_one, norm_sub_rev] at h'
  linarith

/-- Relative perturbation of a ratio whose numerator and denominator lie within `1/4` of one.
The difference `c' - c` equals `c * ((N'-N)*D + N*(D-D')) / (N*D')`, and the denominator norm
is at least `9/16`, so the bound is `(40/9) * r * ‖c‖`, which is at most `8 * ‖c‖ * r`. -/
private theorem ratioMotion_perturb (c c' N N' D D' : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hN : ‖N - 1‖ ≤ 1 / 4) (hD : ‖D - 1‖ ≤ 1 / 4) (hD' : ‖D' - 1‖ ≤ 1 / 4)
    (hmoveN : ‖N' - N‖ ≤ r) (hmoveD : ‖D' - D‖ ≤ r)
    (hc' : c' = c * (N' / N) * (D / D')) :
    ‖c' - c‖ ≤ 8 * ‖c‖ * r := by
  have hN0 : N ≠ 0 := ratioMotion_close_ne_zero hN
  have hD'0 : D' ≠ 0 := ratioMotion_close_ne_zero hD'
  have hNu : ‖N‖ ≤ 5 / 4 := ratioMotion_close_upper hN
  have hDu : ‖D‖ ≤ 5 / 4 := ratioMotion_close_upper hD
  have hNl : 3 / 4 ≤ ‖N‖ := ratioMotion_close_lower hN
  have hD'l : 3 / 4 ≤ ‖D'‖ := ratioMotion_close_lower hD'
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
private theorem ratioMotion_weighted_diff {ι : Type} [Fintype ι] (c y z : ι → ℂ) (M : ℝ)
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

/-- The coefficient sizes of one clock of the retained ratio, summed over the slots, are at most
`1/(8 * slot)`. The slot radius satisfies `slot * (1 + total) ≤ 1/8`, and the reindexing uses the
slot equivalence. -/
private theorem ratioMotion_theta_sum_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (c : Fin 2) :
    ∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
      1 / (8 * κ.slot) := by
  have hreindex : ∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ :=
    (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
  have hle : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
    apply Finset.sum_le_sum
    intro s _
    fin_cases c
    · exact le_add_of_nonneg_left (norm_nonneg _)
    · exact le_add_of_nonneg_right (norm_nonneg _)
  have hT : κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)
      ≤ 1 / 8 :=
    calc κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)
        ≤ κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) κ.slot_pos.le
      _ ≤ 1 / 8 := κ.slot_small
  rw [hreindex]
  refine le_trans hle ?_
  rw [le_div_iff₀ (mul_pos (by norm_num) κ.slot_pos)]
  nlinarith [hT]

/-- Abstract form of the ratio motion: for a retained ratio `Q` whose correction sums on two
points are within `1/4`, the coefficient sizes are at most `1/(8 s)`, and the inverse-slot
coordinates agree, the ratio stays regular at the second point and moves by at most
`‖Q value at first point‖ * ‖z - y‖ / s`. -/
private theorem ratioMotion_abstract {d q : ℕ} (Q : RationalPoleRatio d q) (s : ℝ) (hs : 0 < s)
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
  have hNy0 : 1 + ∑ t, Q.numerator t w * y t ≠ 0 := ratioMotion_close_ne_zero hNy1
  have hDz0 : 1 + ∑ t, Q.denominator t w * z t ≠ 0 := ratioMotion_close_ne_zero hDz1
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
          ratioMotion_weighted_diff (fun t => Q.numerator t w) y z (1 / (8 * s)) hsumN
      _ = ‖z - y‖ / (8 * s) := by ring
  have hmoveD : ‖(1 + ∑ t, Q.denominator t w * z t) - (1 + ∑ t, Q.denominator t w * y t)‖ ≤
      ‖z - y‖ / (8 * s) := by
    rw [add_sub_add_left_eq_sub]
    calc _ ≤ 1 / (8 * s) * ‖z - y‖ :=
          ratioMotion_weighted_diff (fun t => Q.denominator t w) y z (1 / (8 * s)) hsumD
      _ = ‖z - y‖ / (8 * s) := by ring
  have hr : 0 ≤ ‖z - y‖ / (8 * s) := div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hs.le)
  have hc := ratioMotion_perturb (Q.value (y, w)) (Q.value (z, w))
    (1 + ∑ t, Q.numerator t w * y t) (1 + ∑ t, Q.numerator t w * z t)
    (1 + ∑ t, Q.denominator t w * y t) (1 + ∑ t, Q.denominator t w * z t)
    (‖z - y‖ / (8 * s)) hr hNy1 hDy1 hDz1 hmoveN hmoveD hrel
  refine ⟨hRegZ, ?_⟩
  have hs0 : s ≠ 0 := hs.ne'
  calc ‖Q.value (z, w) - Q.value (y, w)‖ ≤ 8 * ‖Q.value (y, w)‖ * (‖z - y‖ / (8 * s)) := hc
    _ = ‖Q.value (y, w)‖ * ‖z - y‖ / s := by
        field_simp

/-- Fixed-inverse perturbations of the retained ratio are relatively Lipschitz.
Use `fastPoleRatio_corrections_small` at both vectors: all four corrections lie within one quarter
of one, so they are nonzero. Regularity transfers because the inverse slot is fixed. By
`field_simp`, the new ratio is the old ratio times the new/old numerator and old/new denominator.
Apply `fastTaylorFalse_relative_ratio` and `fastTaylorFalse_correction_motion`, then cancel eight.
Source: `08-mixed.tex:105–127,646–650,1170–1175`. -/
theorem fastTaylorFalse_ratio_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (y z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot)
    (hinv : z (fastPoleRatio g (fastExtension D)).inverseSlot =
      y (fastPoleRatio g (fastExtension D)).inverseSlot)
    (hreg : (fastPoleRatio g (fastExtension D)).Regular (y, w)) :
    (fastPoleRatio g (fastExtension D)).Regular (z, w) ∧
      ‖(fastPoleRatio g (fastExtension D)).value (z, w) -
        (fastPoleRatio g (fastExtension D)).value (y, w)‖ ≤
      ‖(fastPoleRatio g (fastExtension D)).value (y, w)‖ * ‖z - y‖ / κ.slot := by
  have hN := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y hy w
  have hZ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) z hz w
  have hNnum : ∀ t, (fastPoleRatio g (fastExtension D)).numerator t w =
      fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 := fun t => rfl
  have hDden : ∀ t, (fastPoleRatio g (fastExtension D)).denominator t w =
      fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 := fun t => by
    simp [fastPoleRatio, otherMixedClock]
  have hsumN : ∑ t, ‖(fastPoleRatio g (fastExtension D)).numerator t w‖ ≤ 1 / (8 * κ.slot) := by
    simp only [hNnum]
    exact ratioMotion_theta_sum_le g Φ κ 1
  have hsumD : ∑ t, ‖(fastPoleRatio g (fastExtension D)).denominator t w‖ ≤ 1 / (8 * κ.slot) := by
    simp only [hDden]
    exact ratioMotion_theta_sum_le g Φ κ 0
  exact ratioMotion_abstract (fastPoleRatio g (fastExtension D)) κ.slot κ.slot_pos y z w
    hN.1 hN.2 hZ.1 hZ.2 hsumN hsumD hinv hreg

end Hilbert16.MixedLayers
