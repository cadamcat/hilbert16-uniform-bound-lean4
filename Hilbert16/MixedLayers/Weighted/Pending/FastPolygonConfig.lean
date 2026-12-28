import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch (`08-mixed.tex:261–290`). Take `K₀ := max 1 (256 / f + 256)` (`f = S.fastLower`) and, for `K ≥ K₀`, `T₀ := max (f + 200) (2^{16} K)`
(any larger thresholds work). For `p = (L, W)` in `mixedFastPolygonClocks T K 17` put `S₀ := (K/8)(log ‖L‖ + 1)` and `σ = (S₀ u, S₀ u)`
with a unit `u = exp (i φ)`, `|φ| ≤ 0.4`, `φ = 0` when `Re (W conj L) > 0` and otherwise of the sign that rotates `c = W/L` towards the
right half-plane: the condition `Re (W conj L) > -17 (‖L‖ + ‖W‖)` gives `cos arg c > -17 (1/‖W‖ + 1/‖L‖) ≥ -34/T`, so `|arg c| < π/2 + 0.4`
and `Re (c u) > 0`. Then: `‖L‖ ≥ Re L > T > f + 1`; tilt `2 |S₀ sin φ| < S₀ cos φ` (`tan 0.4 < 1/2`); `S₀ cos 0.4 > (4/f) log (‖L‖ + 2)`
(`K ≥ 256/f`); `4 S₀ < Re L` (third polygon condition); middle damping
`Re (W - 2 c S₀ u) ≥ Re W - 2 S₀ ‖c‖ > 0`: with `ρ = ‖W‖/‖L‖`, the last polygon condition gives
`Re W > ρ (K (log ‖L‖ + 1) - 17) - 17` and also `Re W > T`; if `2 S₀ ρ < T` the second suffices, otherwise `ρ ≥ 4T/(K (log ‖L‖ + 1))`
and the first gives `Re W - 2 S₀ ρ > ρ ((3K/4)(log ‖L‖ + 1) - 17) - 17 > 0`. Real clocks: `φ = 0`, `σ` real. -/
/-- Every polygon clock pair far enough out carries an admissible offset pair, real at real clocks.
Source: `08-mixed.tex:261–290`. -/
private lemma fastPolygonTiltPositive {z : ℂ} (hangle : -‖z‖ / 8 < z.re)
    (hleft : z.re ≤ 0) : 0 < z.re + |z.im| / 4 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have habs : |z.re| < ‖z‖ / 8 := by
    rw [abs_of_nonpos hleft]
    linarith [hangle]
  have habsSq : z.re ^ 2 < (‖z‖ / 8) ^ 2 := by
    have h := (sq_lt_sq₀ (abs_nonneg z.re) (by positivity)).2 habs
    simpa [sq_abs] using h
  have himSq : (‖z‖ / 2) ^ 2 < |z.im| ^ 2 := by
    nlinarith [hnorm, habsSq, sq_abs z.im]
  have him : ‖z‖ / 2 < |z.im| :=
    (sq_lt_sq₀ (by positivity) (abs_nonneg z.im)).mp himSq
  nlinarith [hangle, him]

private lemma fastPolygonMiddleDamping {A T ρ w : ℝ} (hA : 68 ≤ A)
    (hT : 34 < T) (hρ : 0 < ρ) (hbranch : T ≤ A * ρ / 2)
    (hmon : A * ρ < w + 17 * (1 + ρ)) : A * ρ / 2 < w := by
  have hfactor : A / 2 - 17 ≥ A / 4 := by linarith
  have hlarge : T / 2 ≤ A * ρ / 4 := by nlinarith [hbranch]
  have hlarge' : T / 2 ≤ (A / 2 - 17) * ρ := by
    calc
      T / 2 ≤ A * ρ / 4 := hlarge
      _ = (A / 4) * ρ := by ring
      _ ≤ (A / 2 - 17) * ρ := mul_le_mul_of_nonneg_right hfactor hρ.le
  have hcost : 17 < (A / 2 - 17) * ρ := by
    have hT' : 17 < T / 2 := by linarith
    exact lt_of_lt_of_le hT' hlarge'
  have hcompare : A * ρ / 2 < A * ρ - 17 * (1 + ρ) := by nlinarith [hcost]
  have hmain : A * ρ - 17 * (1 + ρ) < w := by linarith [hmon]
  exact hcompare.trans hmain

set_option maxHeartbeats 1000000 in
theorem mixedFast_polygon_config {S : MixedSpec} (h : S.damped = true) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ p ∈ mixedFastPolygonClocks T K 17, ∃ σ : ℂ × ℂ, MixedFastPolygonOK S p.1 p.2 σ ∧
        (p.1.im = 0 → p.2.im = 0 → σ.1.im = 0 ∧ σ.2.im = 0) := by
  let K₀ : ℝ := max 1 (256 / S.fastLower + 256)
  refine ⟨K₀, ?_, ?_⟩
  · exact le_max_left _ _
  · intro K hK
    have hKone : 1 ≤ K := (le_max_left _ _).trans hK
    have hKbig : 256 / S.fastLower ≤ K := by
      have h : 256 / S.fastLower + 256 ≤ K := (le_max_right _ _).trans hK
      linarith
    have hK256 : 256 ≤ K := by
      have h : 256 / S.fastLower + 256 ≤ K := (le_max_right _ _).trans hK
      have hf := S.fastLower_positive
      have hdiv : 0 < 256 / S.fastLower := div_pos (by norm_num) hf
      linarith
    let T₀ : ℝ := max (S.fastLower + 200) (2 ^ 16 * K)
    refine ⟨T₀, ?_, ?_⟩
    · dsimp [T₀]
      have hf := S.fastLower_positive
      have hKpos : 0 < K := by linarith
      positivity
    · intro T hT
      have hTfast : S.fastLower + 200 ≤ T := (le_max_left _ _).trans hT
      have hTscale : 2 ^ 16 * K ≤ T := (le_max_right _ _).trans hT
      have hTbig : (65536 : ℝ) ≤ T := by
        have h : (65536 : ℝ) ≤ 2 ^ 16 * K := by norm_num; nlinarith [hKone]
        exact h.trans hTscale
      intro p hp
      rcases p with ⟨L, W⟩
      have hp' : T < L.re ∧ T < W.re ∧
          K * (Real.log ‖L‖ + 1) < L.re ∧
          -17 * (‖L‖ + ‖W‖) < (W * (starRingEnd ℂ) L).re ∧
          K * (Real.log ‖L‖ + 1) * ‖W‖ < ‖L‖ * W.re + 17 * (‖L‖ + ‖W‖) := by
        simpa [mixedFastPolygonClocks] using hp
      rcases hp' with ⟨hLre, hWre, hLpoly, hAngle, hMiddle⟩
      let n : ℝ := ‖L‖
      let m : ℝ := ‖W‖
      let x : ℝ := Real.log n + 1
      let s : ℝ := K / 8 * x
      let ρ : ℝ := m / n
      let c : ℂ := W / L
      have hTpos : 0 < T := by linarith [hTbig]
      have hnT : T < n := by
        dsimp [n]
        exact lt_of_lt_of_le hLre (Complex.re_le_norm L)
      have hmT : T < m := by
        dsimp [m]
        exact lt_of_lt_of_le hWre (Complex.re_le_norm W)
      have hnpos : 0 < n := by linarith [hTbig, hnT]
      have hmpos : 0 < m := by linarith [hTbig, hmT]
      have hnlarge : 1 ≤ n := by linarith [hTbig, hnT]
      have hlog : 0 ≤ Real.log n := Real.log_nonneg hnlarge
      have hx : 1 ≤ x := by dsimp [x]; linarith
      have hxpos : 0 < x := by linarith
      have hLrePos : 0 < L.re := by linarith [hTpos, hLre]
      have hWrePos : 0 < W.re := by linarith [hTpos, hWre]
      have hLne : L ≠ 0 := by
        intro h
        rw [h] at hLre
        simp at hLre
        linarith [hTpos]
      have hfast : S.fastLower + 1 < n := by
        dsimp [n]
        linarith [hTfast, hnT]
      have hKx : K * x < L.re := by
        simpa [x, n] using hLpoly
      have hspos : 0 < s := by
        dsimp [s]
        positivity
      have hrhon : ρ * n = m := by
        dsimp [ρ, n, m]
        exact div_mul_cancel₀ _ (ne_of_gt hnpos)
      have hrho : 0 < ρ := by
        dsimp [ρ]
        exact div_pos hmpos hnpos
      have hWrel : c * L = W := by
        dsimp [c]
        field_simp [hLne]
      have hcnorm : ‖c‖ = ρ := by simp [c, ρ, n, m, norm_div]
      have hLL : L * (starRingEnd ℂ) L = ((n ^ 2 : ℝ) : ℂ) := by
        dsimp [n]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hActionEq : (W * (starRingEnd ℂ) L).re = c.re * n ^ 2 := by
        calc
          (W * (starRingEnd ℂ) L).re = (c * (L * (starRingEnd ℂ) L)).re := by
            rw [← hWrel]
            congr 1 <;> ring
          _ = c.re * n ^ 2 := by
            rw [hLL, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
      have hT272 : 272 < T := by linarith [hTbig]
      have hTn : T * n < m * n := mul_lt_mul_of_pos_right hmT hnpos
      have hTm : T * m < n * m := mul_lt_mul_of_pos_right hnT hmpos
      have hTsum : 272 * (n + m) < T * (n + m) :=
        mul_lt_mul_of_pos_right hT272 (by positivity)
      have hprodSum : T * (n + m) < 2 * (n * m) := by nlinarith [hTn, hTm]
      have hsmallAngle : 17 * (n + m) < n * m / 8 := by nlinarith [hTsum, hprodSum]
      have hactionLower : -(n * m / 8) < (W * (starRingEnd ℂ) L).re := by
        linarith [hAngle, hsmallAngle]
      have hangleC : -ρ / 8 < c.re := by
        have hscaled : (-ρ / 8) * n ^ 2 < c.re * n ^ 2 := by
          calc
            (-ρ / 8) * n ^ 2 = -(n * m / 8) := by rw [← hrhon]; ring
            _ < (W * (starRingEnd ℂ) L).re := hactionLower
            _ = c.re * n ^ 2 := hActionEq
        exact (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hnpos)).mp hscaled
      have hangleTilt : -‖c‖ / 8 < c.re := by simpa [hcnorm] using hangleC
      have hmon : (K * x) * ρ < W.re + 17 * (1 + ρ) := by
        apply (mul_lt_mul_iff_of_pos_right hnpos).mp
        calc
          ((K * x) * ρ) * n = K * x * m := by rw [← hrhon]; ring
          _ < n * W.re + 17 * (n + m) := by simpa [x, n, m] using hMiddle
          _ = (W.re + 17 * (1 + ρ)) * n := by rw [← hrhon]; ring
      have hA : 68 ≤ K * x := by nlinarith [hK256, hx]
      have hMiddleBound : 4 * s * ρ < W.re := by
        have hscale : 4 * s * ρ = (K * x) * ρ / 2 := by dsimp [s]; ring
        by_cases hsmall : 4 * s * ρ < T
        · linarith [hWre]
        · have hbranch : T ≤ (K * x) * ρ / 2 := by linarith [hscale, hsmall]
          have hmiddle' : (K * x) * ρ / 2 < W.re :=
            fastPolygonMiddleDamping hA (by linarith [hTbig]) hrho hbranch hmon
          linarith [hscale, hmiddle']
      have hlogPlusEq : Real.log (n + 2) = Real.log n + Real.log (1 + 2 / n) := by
        have heq : n + 2 = n * (1 + 2 / n) := by field_simp
        rw [heq, Real.log_mul hnpos.ne' (by positivity)]
      have hlogRatio : Real.log (1 + 2 / n) ≤ 2 / n := by
        calc
          Real.log (1 + 2 / n) ≤ (1 + 2 / n) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = 2 / n := by ring
      have hlogPlus : Real.log (n + 2) ≤ Real.log n + 2 := by
        rw [hlogPlusEq]
        have hdiv : 2 / n ≤ 2 := by
          apply (div_le_iff₀ hnpos).2
          nlinarith [hnlarge]
        linarith
      have hlogcoef : 0 < 4 / S.fastLower := div_pos (by norm_num) S.fastLower_positive
      have hKlo : 32 / S.fastLower ≤ K / 8 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
        calc
          32 / S.fastLower * 8 = 256 / S.fastLower := by ring
          _ ≤ K := hKbig
      have hlogOffset : 4 / S.fastLower * Real.log (n + 2) < s := by
        have hlogCompare : Real.log n + 2 < 8 * (Real.log n + 1) := by linarith [hlog]
        have hleft : 4 / S.fastLower * Real.log (n + 2) ≤
            4 / S.fastLower * (Real.log n + 2) := by
          exact mul_le_mul_of_nonneg_left hlogPlus hlogcoef.le
        have hmid : 4 / S.fastLower * (Real.log n + 2) <
            32 / S.fastLower * (Real.log n + 1) := by
          calc
            4 / S.fastLower * (Real.log n + 2) <
                4 / S.fastLower * (8 * (Real.log n + 1)) :=
              mul_lt_mul_of_pos_left hlogCompare hlogcoef
            _ = 32 / S.fastLower * (Real.log n + 1) := by ring
        have hright : 32 / S.fastLower * (Real.log n + 1) ≤ s := by
          dsimp [s, x]
          exact mul_le_mul_of_nonneg_right hKlo (by linarith [hlog])
        exact lt_of_le_of_lt hleft (lt_of_lt_of_le hmid hright)
      have huRe : (if c.re ≤ 0 then if 0 < c.im then (1 : ℂ) - (1 / 4 : ℝ) * Complex.I
          else (1 : ℂ) + (1 / 4 : ℝ) * Complex.I else 1).re = 1 := by
        split_ifs <;> norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      let u : ℂ := if c.re ≤ 0 then if 0 < c.im then (1 : ℂ) - (1 / 4 : ℝ) * Complex.I
        else (1 : ℂ) + (1 / 4 : ℝ) * Complex.I else 1
      have huRe' : u.re = 1 := by simpa [u] using huRe
      have huIm : |u.im| ≤ 1 / 4 := by
        dsimp [u]
        split_ifs <;> norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have hquarterNorm : ‖(1 / 4 : ℝ) * Complex.I‖ = 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_I]
        norm_num
      have huNorm : ‖u‖ ≤ 2 := by
        dsimp [u]
        split_ifs with h1 h2
        · calc
            ‖(1 : ℂ) - (1 / 4 : ℝ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 4 : ℝ) * Complex.I‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_one, hquarterNorm]; norm_num
        · calc
            ‖(1 : ℂ) + (1 / 4 : ℝ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 4 : ℝ) * Complex.I‖ := norm_add_le _ _
            _ ≤ 2 := by rw [norm_one, hquarterNorm]; norm_num
        · norm_num
      have hrotate : 0 < (c * u).re := by
        by_cases hcre : 0 < c.re
        · have huEq : u = 1 := by simp [u, not_le.mpr hcre]
          simpa [huEq] using hcre
        · have hcre0 : c.re ≤ 0 := le_of_not_gt hcre
          by_cases hci : 0 < c.im
          · have huEq : u = (1 : ℂ) - (1 / 4 : ℝ) * Complex.I := by simp [u, hcre0, hci]
            have hprod : (c * ((1 : ℂ) - (1 / 4 : ℝ) * Complex.I)).re = c.re + c.im / 4 := by
              have hre : ((1 : ℂ) - (1 / 4 : ℝ) * Complex.I).re = 1 := by
                norm_num [Complex.sub_re, Complex.mul_re]
              have him : ((1 : ℂ) - (1 / 4 : ℝ) * Complex.I).im = -(1 / 4 : ℝ) := by
                norm_num [Complex.sub_im, Complex.mul_im]
              rw [Complex.mul_re, hre, him]
              ring
            have habs : |c.im| = c.im := abs_of_pos hci
            have ht := fastPolygonTiltPositive hangleTilt hcre0
            rw [habs] at ht
            rw [huEq, hprod]
            linarith
          · have hci0 : c.im ≤ 0 := le_of_not_gt hci
            have huEq : u = (1 : ℂ) + (1 / 4 : ℝ) * Complex.I := by simp [u, hcre0, hci]
            have hprod : (c * ((1 : ℂ) + (1 / 4 : ℝ) * Complex.I)).re = c.re - c.im / 4 := by
              have hre : ((1 : ℂ) + (1 / 4 : ℝ) * Complex.I).re = 1 := by
                norm_num [Complex.add_re, Complex.mul_re]
              have him : ((1 : ℂ) + (1 / 4 : ℝ) * Complex.I).im = 1 / 4 := by
                norm_num [Complex.add_im, Complex.mul_im]
              rw [Complex.mul_re, hre, him]
              ring
            have habs : |c.im| = -c.im := abs_of_nonpos hci0
            have ht := fastPolygonTiltPositive hangleTilt hcre0
            rw [habs] at ht
            rw [huEq, hprod]
            linarith
      have huTilted : ‖u‖ ≤ 2 := huNorm
      let σ : ℂ × ℂ := ((s : ℂ) * u, (s : ℂ) * u)
      have hσre : σ.1.re = s := by
        dsimp [σ]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, huRe']
      have hσre₂ : σ.2.re = s := by simpa [σ] using hσre
      have hσim : |σ.1.im| ≤ s / 4 := by
        dsimp [σ]
        have him : ((s : ℂ) * u).im = s * u.im := by simp [Complex.mul_im]
        rw [him, abs_mul, abs_of_nonneg hspos.le]
        calc
          s * |u.im| ≤ s * (1 / 4) := mul_le_mul_of_nonneg_left huIm hspos.le
          _ = s / 4 := by ring
      have hσtilt : 2 * |σ.1.im| < σ.1.re := by rw [hσre]; linarith [hσim, hspos]
      have hσtilt₂ : 2 * |σ.2.im| < σ.2.re := by simpa [σ] using hσtilt
      have hrotScale : (c * σ.1).re = s * (c * u).re := by
        dsimp [σ]
        simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hcsigma : 0 < (c * σ.1).re := by rw [hrotScale]; exact mul_pos hspos hrotate
      have hσnorm : ‖σ.1‖ ≤ 2 * s := by
        calc
          ‖σ.1‖ = ‖(s : ℂ)‖ * ‖u‖ := by dsimp [σ]; rw [norm_mul]
          _ = s * ‖u‖ := by simp [Complex.norm_real, Real.norm_of_nonneg hspos.le]
          _ ≤ s * 2 := mul_le_mul_of_nonneg_left huNorm hspos.le
          _ = 2 * s := by ring
      have hnormcsigma : ‖c * σ.1‖ ≤ 2 * s * ρ := by
        calc
          ‖c * σ.1‖ = ‖c‖ * ‖σ.1‖ := norm_mul _ _
          _ ≤ ‖c‖ * (2 * s) := mul_le_mul_of_nonneg_left hσnorm (norm_nonneg _)
          _ = 2 * s * ρ := by rw [hcnorm]; ring
      have hcreBound : (c * σ.1).re ≤ 2 * s * ρ :=
        (Complex.re_le_norm _).trans hnormcsigma
      have hMiddleSigma : 0 < (W - c * (σ.1 + σ.2)).re := by
        have hsum : σ.1 + σ.2 = (2 : ℂ) * σ.1 := by dsimp [σ]; ring
        have hmul : c * (σ.1 + σ.2) = (2 : ℂ) * (c * σ.1) := by rw [hsum]; ring
        have hsumRe : (c * (σ.1 + σ.2)).re = 2 * (c * σ.1).re := by
          rw [hmul]
          norm_num [Complex.mul_re]
        have htwice : 2 * (c * σ.1).re ≤ 4 * s * ρ := by
          calc
            2 * (c * σ.1).re ≤ 2 * (2 * s * ρ) := mul_le_mul_of_nonneg_left hcreBound (by norm_num)
            _ = 4 * s * ρ := by ring
        rw [Complex.sub_re, hsumRe]
        have hpos : 2 * (c * σ.1).re < W.re := lt_of_le_of_lt htwice hMiddleBound
        exact sub_pos.mpr hpos
      have hshort : 2 * (σ.1.re + σ.2.re) < L.re := by
        rw [hσre]
        have hKxpos : 0 < K * x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 68) hA
        have h4s : 4 * s < K * x := by
          calc
            4 * s = (K * x) / 2 := by change 4 * (K / 8 * x) = (K * x) / 2; ring
            _ < K * x := by
              have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
              calc
                (K * x) / 2 = K * x * (1 / 2) := by ring
                _ < K * x * 1 := mul_lt_mul_of_pos_left hhalf hKxpos
                _ = K * x := by ring
        calc
          2 * (s + s) = 4 * s := by ring
          _ < K * x := h4s
          _ < L.re := hKx
      have hlogσ : 4 / S.fastLower * Real.log (‖L‖ + 2) < σ.1.re := by
        rw [hσre]
        change 4 / S.fastLower * Real.log (n + 2) < s
        exact hlogOffset
      have hreal : L.im = 0 → W.im = 0 → σ.1.im = 0 ∧ σ.2.im = 0 := by
        intro hLi hWi
        have hcReal : 0 < c.re := by
          have hWform : W.re = c.re * L.re := by
            calc
              W.re = (c * L).re := by rw [hWrel]
              _ = c.re * L.re - c.im * L.im := by rw [Complex.mul_re]
              _ = c.re * L.re := by rw [hLi]; ring
          have hprod : 0 < c.re * L.re := by rw [← hWform]; exact hWrePos
          by_contra hc
          have hcre0 : c.re ≤ 0 := le_of_not_gt hc
          have hnonpos : c.re * L.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcre0 hLrePos.le
          exact (not_le_of_gt hprod) hnonpos
        have huEq : u = 1 := by
          dsimp [u]
          rw [if_neg (not_le.mpr hcReal)]
        constructor
        · change ((s : ℂ) * u).im = 0
          rw [huEq]
          simp
        · change ((s : ℂ) * u).im = 0
          rw [huEq]
          simp
      refine ⟨σ, ?_, hreal⟩
      refine ⟨hfast, ?_, ?_, hMiddleSigma, hσtilt, hσtilt₂, hlogσ, ?_, hshort⟩
      · change 0 < (W / L * σ.1).re
        simpa [c] using hcsigma
      · change 0 < (W / L * σ.2).re
        simpa [c, σ] using hcsigma
      · simpa [σ] using hlogσ

end Hilbert16.MixedLayers
