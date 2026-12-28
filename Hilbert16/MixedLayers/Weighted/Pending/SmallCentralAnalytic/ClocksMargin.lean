import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
/-!
# Outer clock and box margins for the small-slope passage

Unit balls about inner small-slope clocks stay inside the outer small-slope clocks, and the inner
coefficient box sits inside the outer coefficient box.
Source: `08-mixed.tex:209–325,282–297`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

theorem mixedSmallSlope_pos (S : MixedSpec) : 0 < mixedSmallSlope S := by
  unfold mixedSmallSlope
  have hL : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  exact one_div_pos.mpr (by linarith)

theorem mixedSmallSlope_le_one (S : MixedSpec) : mixedSmallSlope S ≤ 1 := by
  unfold mixedSmallSlope
  have hL : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- Unit balls about inner small-slope clocks lie in the outer small-slope clocks.
Source: `08-mixed.tex:282–297`. -/
theorem mixedSmallClocks_margin {S : MixedSpec} {T K : ℝ} (hK : 1 ≤ K) (hT : 64 * K + 68 ≤ T) :
    ∀ p ∈ mixedSmallClocks S T K 1, Metric.ball p 1 ⊆ mixedSmallClocks S (T / 2) (K / 2) 17 := by
  intro p hp
  rcases p with ⟨L, W⟩
  rcases hp with ⟨hg, hWnorm, hWre⟩
  have hTr : T < L.re := hg.1
  have hTw : T < W.re := hg.2.1
  have hT132 : 132 ≤ T := by linarith [hK, hT]
  let r : ℝ := L.re
  let w : ℝ := W.re
  let n : ℝ := ‖L‖
  let m : ℝ := ‖W‖
  let σ : ℝ := mixedSmallSlope S
  have hσpos : 0 < σ := mixedSmallSlope_pos S
  have hσle : σ ≤ 1 := mixedSmallSlope_le_one S
  have hrn : r ≤ n := by simpa [r, n] using Complex.re_le_norm L
  have hwm : w ≤ m := by simpa [w, m] using Complex.re_le_norm W
  have hrLarge : 132 < r := by dsimp [r] at *; linarith
  have hwLarge : 132 < w := by dsimp [w] at *; linarith
  have hnLarge : 132 < n := lt_of_lt_of_le hrLarge hrn
  have hmLarge : 132 < m := lt_of_lt_of_le hwLarge hwm
  have hell_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by dsimp [n]; linarith [hrn, hTr, hT132])
  have hnp_large : 1 ≤ n := by linarith
  have hKhalf : 0 ≤ K / 2 := by positivity
  have hRK : K + 2 ≤ r := by dsimp [r] at *; linarith [hK, hT, hTr]
  have hWnorm' : m < σ * n := by simpa [m, n, σ] using hWnorm
  have hWre' : w < σ * r := by simpa [w, r, σ] using hWre
  have hσrLarge : 132 < σ * r := lt_trans hwLarge hWre'
  have hσnLarge : 132 < σ * n := lt_of_lt_of_le hσrLarge (mul_le_mul_of_nonneg_left hrn hσpos.le)
  intro q hq
  rcases q with ⟨L', W'⟩
  change dist (L', W') (L, W) < 1 at hq
  have hqnorm : ‖(L', W') - (L, W)‖ < 1 := by simpa [dist_eq_norm] using hq
  have hLd : ‖L' - L‖ < 1 := by
    have h := (norm_fst_le (x := (L', W') - (L, W))).trans_lt hqnorm
    simpa using h
  have hWd : ‖W' - W‖ < 1 := by
    have h := (norm_snd_le (x := (L', W') - (L, W))).trans_lt hqnorm
    simpa using h
  let rp : ℝ := L'.re
  let wp : ℝ := W'.re
  let np : ℝ := ‖L'‖
  let mp : ℝ := ‖W'‖
  let ell : ℝ := Real.log n
  have hReLd : |rp - r| < 1 := by
    have h := (Complex.abs_re_le_norm (L' - L)).trans_lt hLd
    simpa [rp, r] using h
  have hReWd : |wp - w| < 1 := by
    have h := (Complex.abs_re_le_norm (W' - W)).trans_lt hWd
    simpa [wp, w] using h
  have hReLlo : r - 1 < rp := by have := abs_lt.mp hReLd; linarith
  have hReWlo : w - 1 < wp := by have := abs_lt.mp hReWd; linarith
  have hReWhi : wp < w + 1 := by have := abs_lt.mp hReWd; linarith
  have hNormLhi : np < n + 1 := by
    dsimp [np, n]
    calc
      ‖L'‖ = ‖(L' - L) + L‖ := by congr 1; abel
      _ ≤ ‖L' - L‖ + ‖L‖ := norm_add_le _ _
      _ < 1 + ‖L‖ := by linarith [hLd]
      _ = ‖L‖ + 1 := by ring
  have hNormWhi : mp < m + 1 := by
    dsimp [mp, m]
    calc
      ‖W'‖ = ‖(W' - W) + W‖ := by congr 1; abel
      _ ≤ ‖W' - W‖ + ‖W‖ := norm_add_le _ _
      _ < 1 + ‖W‖ := by linarith [hWd]
      _ = ‖W‖ + 1 := by ring
  have hNormLlo : n - 1 < np := by
    have h : n < 1 + np := by
      dsimp [n, np]
      calc
        ‖L‖ = ‖(L - L') + L'‖ := by congr 1; abel
        _ ≤ ‖L - L'‖ + ‖L'‖ := norm_add_le _ _
        _ = ‖L' - L‖ + ‖L'‖ := by rw [norm_sub_rev]
        _ < 1 + ‖L'‖ := by linarith [hLd]
    linarith
  have hNormWlo : m - 1 < mp := by
    have h : m < 1 + mp := by
      dsimp [m, mp]
      calc
        ‖W‖ = ‖(W - W') + W'‖ := by congr 1; abel
        _ ≤ ‖W - W'‖ + ‖W'‖ := norm_add_le _ _
        _ = ‖W' - W‖ + ‖W'‖ := by rw [norm_sub_rev]
        _ < 1 + ‖W'‖ := by linarith [hWd]
    linarith
  have hnpos : 0 < n := by linarith
  have hnppos : 0 < np := by linarith
  have hratioPos : 0 < 1 + 1 / n := by positivity
  have hlogRatio : Real.log (1 + 1 / n) ≤ 1 / n := by
    calc
      Real.log (1 + 1 / n) ≤ (1 + 1 / n) - 1 := Real.log_le_sub_one_of_pos hratioPos
      _ = 1 / n := by ring
  have hinv : 1 / n ≤ 1 := (div_le_iff₀ hnpos).2 (by nlinarith [hnp_large])
  have hlogNplus : Real.log (n + 1) = Real.log n + Real.log (1 + 1 / n) := by
    have harg : n + 1 = n * (1 + 1 / n) := by field_simp
    rw [harg, Real.log_mul hnpos.ne' (ne_of_gt hratioPos)]
  have hlogNp : Real.log np ≤ ell + 1 := by
    calc
      Real.log np ≤ Real.log (n + 1) := Real.log_le_log hnppos hNormLhi.le
      _ = Real.log n + Real.log (1 + 1 / n) := hlogNplus
      _ ≤ ell + 1 := by dsimp [ell]; linarith [hlogRatio, hinv]
  have hsumLo : n + m - 2 < np + mp := by linarith [hNormLlo, hNormWlo]
  have hProdPert : |((W' * (starRingEnd ℂ) L').re - (W * (starRingEnd ℂ) L).re)| < n + m + 1 := by
    have hconj : (starRingEnd ℂ) L' = (starRingEnd ℂ) L + (starRingEnd ℂ) (L' - L) := by
      calc
        (starRingEnd ℂ) L' = (starRingEnd ℂ) (L + (L' - L)) := by congr 1; abel
        _ = (starRingEnd ℂ) L + (starRingEnd ℂ) (L' - L) := map_add _ _ _
    have hcomplex : W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L =
        (W' - W) * (starRingEnd ℂ) L + W' * (starRingEnd ℂ) (L' - L) := by
      rw [hconj]
      ring
    have hterm₁ : ‖W' - W‖ * n < n := mul_lt_mul_of_pos_right hWd hnpos |> fun h => by simpa using h
    have hterm₂ : ‖W'‖ * ‖L' - L‖ ≤ m + 1 := by
      calc
        ‖W'‖ * ‖L' - L‖ ≤ (m + 1) * ‖L' - L‖ :=
          mul_le_mul_of_nonneg_right hNormWhi.le (norm_nonneg _)
        _ ≤ (m + 1) * 1 := mul_le_mul_of_nonneg_left hLd.le (by linarith [hmLarge])
        _ = m + 1 := by ring
    have hconjL : ‖(starRingEnd ℂ) L‖ = n := by simp [n]
    have hconjDiff : ‖(starRingEnd ℂ) (L' - L)‖ = ‖L' - L‖ := by
      simpa using Complex.norm_conj (L' - L)
    have hnorm : ‖W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L‖ < n + m + 1 := by
      calc
        _ = ‖(W' - W) * (starRingEnd ℂ) L + W' * (starRingEnd ℂ) (L' - L)‖ := by rw [hcomplex]
        _ ≤ ‖(W' - W) * (starRingEnd ℂ) L‖ + ‖W' * (starRingEnd ℂ) (L' - L)‖ := norm_add_le _ _
        _ = ‖W' - W‖ * n + ‖W'‖ * ‖L' - L‖ := by rw [norm_mul, norm_mul, hconjL, hconjDiff]
        _ < n + (m + 1) := add_lt_add_of_lt_of_le hterm₁ hterm₂
        _ = n + m + 1 := by ring
    calc
      _ = |(W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L).re| := by simp
      _ ≤ ‖W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L‖ := Complex.abs_re_le_norm _
      _ < n + m + 1 := hnorm
  have hSlarge : K + 33 < 15 * (n + m) := by linarith [hT, hTr, hTw, hrn, hwm]
  have hS35 : 35 < 15 * (n + m) := by linarith [hT132, hTr, hTw, hrn, hwm]
  have hBallarge : T / 2 < rp := by linarith [hT132, hTr, hReLlo]
  have hBwallarge : T / 2 < wp := by linarith [hT132, hTw, hReWlo]
  refine ⟨⟨hBallarge, hBwallarge, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hlog : Real.log np + 1 ≤ ell + 2 := by dsimp [ell]; linarith [hlogNp]
    have hcoef : (K / 2) * (Real.log np + 1) ≤ (K / 2) * (ell + 2) :=
      mul_le_mul_of_nonneg_left hlog hKhalf
    have hpolyB : (K / 2) * (ell + 2) < (r + K) / 2 := by nlinarith [hg.2.2.1]
    have hrK : (r + K) / 2 ≤ r - 1 := by linarith [hRK]
    linarith [hcoef, hpolyB, hrK, hReLlo]
  · have hnewLo : -2 * (n + m) - 1 < (W' * (starRingEnd ℂ) L').re := by
      have h := abs_lt.mp hProdPert
      have hOldAction : -(n + m) < (W * (starRingEnd ℂ) L).re := by
        simpa [Complex.mul_re, n, m] using hg.2.2.2.1
      linarith [hOldAction]
    linarith [hsumLo, hnewLo, hS35]
  · have hlog : Real.log np + 1 ≤ ell + 2 := by dsimp [ell]; linarith [hlogNp]
    have hlogNonneg : 0 ≤ ell := by dsimp [ell]; exact hell_nonneg
    have hcoef₁ : (K / 2) * (Real.log np + 1) ≤ (K / 2) * (ell + 2) :=
      mul_le_mul_of_nonneg_left hlog hKhalf
    have hcoefNonneg : 0 ≤ (K / 2) * (ell + 2) := by positivity
    have hmpNonneg : 0 ≤ mp := norm_nonneg _
    have hLhsUpper : (K / 2) * (Real.log np + 1) * mp ≤
        (K / 2) * (ell + 2) * (m + 1) := by
      calc
        (K / 2) * (Real.log np + 1) * mp ≤ (K / 2) * (ell + 2) * mp :=
          mul_le_mul_of_nonneg_right hcoef₁ hmpNonneg
        _ ≤ (K / 2) * (ell + 2) * (m + 1) :=
          mul_le_mul_of_nonneg_left hNormWhi.le hcoefNonneg
    have hwminus : 0 < w - 1 := by linarith [hwLarge]
    have hprod1 : (n - 1) * (w - 1) < np * (w - 1) :=
      mul_lt_mul_of_pos_right hNormLlo hwminus
    have hprod2 : np * (w - 1) < np * wp :=
      mul_lt_mul_of_pos_left hReWlo hnppos
    have hprodLower : n * w - n - w + 1 < np * wp := by nlinarith only [hprod1, hprod2]
    have hRhsLower : n * w - n - w + 1 + 17 * (n + m) - 34 <
        np * wp + 17 * (np + mp) := by
      nlinarith only [hprodLower, hsumLo]
    have hposProduct : 0 ≤ (K / 2) * ell * (m - 1) :=
      mul_nonneg (mul_nonneg hKhalf hlogNonneg) (by linarith [hmLarge])
    have hBltRhs : (K / 2) * (ell + 2) * (m + 1) <
        n * w - n - w + 1 + 17 * (n + m) - 34 := by
      have hInnerE : K * (ell + 1) * m < n * w + (n + m) := by
        simpa [n, m, w, ell] using hg.2.2.2.2
      nlinarith only [hInnerE, hSlarge, hposProduct, hwm]
    exact lt_of_le_of_lt hLhsUpper (lt_trans hBltRhs hRhsLower)
  · change mp < 17 * σ * np
    have h1 : 17 * σ * (n - 1) < 17 * σ * np :=
      mul_lt_mul_of_pos_left hNormLlo (by linarith [hσpos])
    have hexp : 17 * σ * (n - 1) = 17 * (σ * n) - 17 * σ := by ring
    linarith [hNormWhi, hWnorm', hσnLarge, hσle, hexp, h1]
  · change wp < 17 * σ * rp
    have h1 : 17 * σ * (r - 1) < 17 * σ * rp :=
      mul_lt_mul_of_pos_left hReLlo (by linarith [hσpos])
    have hexp : 17 * σ * (r - 1) = 17 * (σ * r) - 17 * σ := by ring
    linarith [hReWhi, hWre', hσrLarge, hσle, hexp, h1]

/-- The inner coefficient box sits inside the outer coefficient box. -/
theorem mixedSmallInnerBox_subset_outer {S : MixedSpec} (G : MixedTreeCoefficients S) :
    mixedSmallInnerBox G ⊆ mixedSmallOuterBox G := by
  intro x hx
  have hA : 0 < G.amplitude := G.amplitude_positive
  have hI : 0 < G.inputRadius := G.input_positive
  have hP : 0 < G.parameterRadius := G.parameter_positive
  rcases hx with ⟨hL, hR, hstate, hparam⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_trans hL (by linarith)
  · exact lt_trans hR (by linarith)
  · exact lt_trans hstate (by linarith)
  · exact lt_trans hparam (by linarith)

end Hilbert16.MixedLayers
