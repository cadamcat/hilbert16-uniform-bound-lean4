import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.Weighted.Pending.FastClockPartsOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastImaginarySegment
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonFrozen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonOKOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonPathIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonReal
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonSolution
/-!
# The continued passage is the endpoint of the polygon solution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! ### Private helpers

The two segment facts used below (the polygon clock region and the admissible symmetric offsets are preserved when
the imaginary parts of both clocks are scaled by `t ∈ [0, 1]`) are proved here in private copies, so that this
file does not depend on the separately stated versions. -/

private theorem outputDivRe_aux (W L : ℂ) :
    (W / L).re = (W.re * L.re + W.im * L.im) / (L.re * L.re + L.im * L.im) := by
  rw [Complex.div_re, Complex.normSq_apply]
  ring

private theorem outputNormSq_aux (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem outputLineNormSq_aux (t : ℝ) (z : ℂ) :
    ‖(⟨z.re, t * z.im⟩ : ℂ)‖ ^ 2 = z.re ^ 2 + t ^ 2 * z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]
  ring

private theorem outputLineNorm_le_aux {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    ‖(⟨z.re, t * z.im⟩ : ℂ)‖ ≤ ‖z‖ := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [outputLineNormSq_aux, outputNormSq_aux]
  nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg z.im)]

private theorem outputLineNorm_lower_aux {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    t * ‖z‖ ≤ ‖(⟨z.re, t * z.im⟩ : ℂ)‖ := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  apply (sq_le_sq₀ (mul_nonneg ht.1 (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, outputLineNormSq_aux, outputNormSq_aux]
  nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg z.re)]

/-- Convex combination of two positive reals is positive. -/
private theorem outputConvex_pos {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < (1 - u) * x + u * y := by
  have hm : 0 < min x y := lt_min hx hy
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.2 hu1),
    mul_le_mul_of_nonneg_left (min_le_right x y) hu0]

private theorem outputQuot_pos_iff (a P N s : ℝ) (hN : 0 < N) :
    0 < a - P / N * (2 * s) ↔ 0 < a * N - 2 * s * P := by
  have e : a - P / N * (2 * s) = (a * N - 2 * s * P) / N := by
    field_simp
  rw [e, div_pos_iff_of_pos_right hN]

private theorem outputG_pos_aux {a b c d s u : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s) (hcs : 4 * s < c)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hG1 : 0 < a * (c * c + d * d) - 2 * s * (a * c + b * d)) :
    0 < a * (c * c + u * (d * d)) - 2 * s * (a * c + u * (b * d)) := by
  have hG0 : 0 < a * (c * c) - 2 * s * (a * c) := by
    have e : a * (c * c) - 2 * s * (a * c) = (a * c) * (c - 2 * s) := by ring
    rw [e]
    exact mul_pos (mul_pos ha hc) (by linarith)
  have e : a * (c * c + u * (d * d)) - 2 * s * (a * c + u * (b * d)) =
      (1 - u) * (a * (c * c) - 2 * s * (a * c)) +
        u * (a * (c * c + d * d) - 2 * s * (a * c + b * d)) := by
    ring
  rw [e]
  exact outputConvex_pos hG0 hG1 hu0 hu1

/-- The clock-scaling decay inequality for the homogeneous action, in real form. -/
private theorem outputDecay_aux {a b c d R δ u nW nL nWt nLt : ℝ} (ha : 0 < a) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hRc : R < c) (hmain : (R - δ) * nW < (a + δ) * nL)
    (hnW : nW ^ 2 = a ^ 2 + b ^ 2) (hnL : nL ^ 2 = c ^ 2 + d ^ 2)
    (hnWt : nWt ^ 2 = a ^ 2 + u * b ^ 2) (hnLt : nLt ^ 2 = c ^ 2 + u * d ^ 2)
    (hnW0 : 0 ≤ nW) (hnL0 : 0 ≤ nL) (hnWt0 : 0 ≤ nWt) (hnLt0 : 0 ≤ nLt) :
    (R - δ) * nWt < (a + δ) * nLt := by
  have hA : 0 < a + δ := by linarith
  have hnLtpos : 0 < nLt := by
    have hc2 : 0 < c ^ 2 := by positivity
    have hud : 0 ≤ u * d ^ 2 := mul_nonneg hu0 (sq_nonneg d)
    nlinarith
  by_cases hRδ : R ≤ δ
  · have h1 : (R - δ) * nWt ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hnWt0
    have h2 : 0 < (a + δ) * nLt := mul_pos hA hnLtpos
    linarith
  · push_neg at hRδ
    have hB : 0 < R - δ := by linarith
    have hBa : (R - δ) * a < (a + δ) * c := by
      nlinarith [mul_pos (sub_pos.2 hRc) ha, mul_nonneg hδ (add_nonneg ha.le hc.le)]
    have hBa0 : 0 < (R - δ) * a := mul_pos hB ha
    have hD0 : ((R - δ) * a) ^ 2 < ((a + δ) * c) ^ 2 :=
      (sq_lt_sq₀ hBa0.le (mul_nonneg hA.le hc.le)).2 hBa
    have hD1 : ((R - δ) * nW) ^ 2 < ((a + δ) * nL) ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg hB.le hnW0) (mul_nonneg hA.le hnL0)).2 hmain
    have hkey : ((a + δ) * nLt) ^ 2 - ((R - δ) * nWt) ^ 2 =
        (1 - u) * (((a + δ) * c) ^ 2 - ((R - δ) * a) ^ 2) +
          u * (((a + δ) * nL) ^ 2 - ((R - δ) * nW) ^ 2) := by
      simp only [mul_pow, hnWt, hnLt, hnW, hnL]
      ring
    have hpos : 0 < ((a + δ) * nLt) ^ 2 - ((R - δ) * nWt) ^ 2 := by
      rw [hkey]
      exact outputConvex_pos (sub_pos.2 hD0) (sub_pos.2 hD1) hu0 hu1
    have hsq : ((R - δ) * nWt) ^ 2 < ((a + δ) * nLt) ^ 2 := by linarith
    exact (sq_lt_sq₀ (mul_nonneg hB.le hnWt0) (mul_nonneg hA.le hnLt0)).1 hsq

/-- The polygon clock region is preserved when the imaginary parts of both clocks are scaled by `t ∈ [0, 1]`. -/
private theorem outputPolyClocks_line_aux {T K δ : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hδ : 0 ≤ δ) {L W : ℂ}
    (hp : (L, W) ∈ mixedFastPolygonClocks T K δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((⟨L.re, t * L.im⟩ : ℂ), (⟨W.re, t * W.im⟩ : ℂ)) ∈ mixedFastPolygonClocks T K δ := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2' : t ^ 2 ≤ 1 := by nlinarith [ht0, ht1]
  have ht2t : t ^ 2 - t ≤ 0 := by nlinarith [ht0, ht1]
  simp only [mixedFastPolygonClocks, Set.mem_setOf_eq] at hp
  obtain ⟨hL1, hW1, hL2, hLW, hbig⟩ := hp
  have hLpos : 0 < L.re := by linarith
  have hWpos : 0 < W.re := by linarith
  obtain ⟨Lt, hLt⟩ : ∃ z : ℂ, z = (⟨L.re, t * L.im⟩ : ℂ) := ⟨_, rfl⟩
  obtain ⟨Wt, hWt⟩ : ∃ z : ℂ, z = (⟨W.re, t * W.im⟩ : ℂ) := ⟨_, rfl⟩
  rw [← hLt, ← hWt]
  have hLtre : Lt.re = L.re := by rw [hLt]
  have hWtre : Wt.re = W.re := by rw [hWt]
  have hLtim : Lt.im = t * L.im := by rw [hLt]
  have hWtim : Wt.im = t * W.im := by rw [hWt]
  have hLtsq : ‖Lt‖ ^ 2 = L.re ^ 2 + t ^ 2 * L.im ^ 2 := by
    rw [hLt]; exact outputLineNormSq_aux t L
  have hWtsq : ‖Wt‖ ^ 2 = W.re ^ 2 + t ^ 2 * W.im ^ 2 := by
    rw [hWt]; exact outputLineNormSq_aux t W
  have hLtn : ‖Lt‖ ≤ ‖L‖ := by rw [hLt]; exact outputLineNorm_le_aux ht L
  have hWtn : ‖Wt‖ ≤ ‖W‖ := by rw [hWt]; exact outputLineNorm_le_aux ht W
  have hLtl : t * ‖L‖ ≤ ‖Lt‖ := by rw [hLt]; exact outputLineNorm_lower_aux ht L
  have hWtl : t * ‖W‖ ≤ ‖Wt‖ := by rw [hWt]; exact outputLineNorm_lower_aux ht W
  have hLtpos : 0 < ‖Lt‖ := by
    have h := Complex.re_le_norm Lt
    rw [hLtre] at h
    linarith
  have hcross : (Wt * (starRingEnd ℂ) Lt).re = W.re * L.re + t ^ 2 * (W.im * L.im) := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hWtre, hLtre, hWtim, hLtim]
    ring
  have hcrossE : (W * (starRingEnd ℂ) L).re = W.re * L.re + W.im * L.im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hEnd : 0 < W.re * L.re + W.im * L.im + δ * (‖L‖ + ‖W‖) := by
    rw [hcrossE] at hLW
    linarith
  have hacpos : 0 < W.re * L.re := mul_pos hWpos hLpos
  have hg : 0 < W.re * L.re + t ^ 2 * (W.im * L.im) + t * (δ * (‖L‖ + ‖W‖)) := by
    by_cases hbd : 0 ≤ W.im * L.im
    · have h1 : 0 ≤ t ^ 2 * (W.im * L.im) := mul_nonneg ht2 hbd
      have h2 : 0 ≤ t * (δ * (‖L‖ + ‖W‖)) := mul_nonneg ht0 (mul_nonneg hδ (by positivity))
      linarith
    · have hbd' : W.im * L.im < 0 := not_le.mp hbd
      have hX : 0 ≤ (W.im * L.im) * (t ^ 2 - t) :=
        mul_nonneg_of_nonpos_of_nonpos hbd'.le ht2t
      have hconv := outputConvex_pos hacpos hEnd ht0 ht1
      linarith
  have hP4 : -δ * (‖Lt‖ + ‖Wt‖) < (Wt * (starRingEnd ℂ) Lt).re := by
    rw [hcross]
    have h1 : t * (δ * (‖L‖ + ‖W‖)) ≤ δ * (‖Lt‖ + ‖Wt‖) := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add hLtl hWtl) hδ]
    linarith [h1, hg]
  have hLtlog : Real.log ‖Lt‖ ≤ Real.log ‖L‖ := Real.log_le_log hLtpos hLtn
  have hRc : K * (Real.log ‖Lt‖ + 1) ≤ K * (Real.log ‖L‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have hmain : (K * (Real.log ‖L‖ + 1) - δ) * ‖Wt‖ < (W.re + δ) * ‖Lt‖ :=
    outputDecay_aux hWpos hLpos hδ ht2 ht2' hL2 (by linarith [hbig]) (outputNormSq_aux W)
      (outputNormSq_aux L) hWtsq hLtsq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _)
  have hK1 : K * (Real.log ‖Lt‖ + 1) * ‖Wt‖ ≤ K * (Real.log ‖L‖ + 1) * ‖Wt‖ :=
    mul_le_mul_of_nonneg_right hRc (norm_nonneg _)
  simp only [mixedFastPolygonClocks, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, hP4, ?_⟩
  · rw [hLtre]; exact hL1
  · rw [hWtre]; exact hW1
  · rw [hLtre]; linarith
  · rw [hWtre]; linarith [hK1, hmain]

/-- The admissible symmetric offsets are preserved when the imaginary parts of both clocks are scaled by `t ∈ [0, 1]`. -/
private theorem outputPolyOK_line_aux {S : MixedSpec} {L W : ℂ} {s : ℝ}
    (hσ : MixedFastPolygonOK S L W ((s : ℂ), (s : ℂ))) (hpos : 0 < (W * (starRingEnd ℂ) L).re)
    (hWre : 0 < W.re) (hLf : S.fastLower + 1 < L.re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MixedFastPolygonOK S (⟨L.re, t * L.im⟩ : ℂ) (⟨W.re, t * W.im⟩ : ℂ) ((s : ℂ), (s : ℂ)) := by
  have hf : 0 < S.fastLower := S.fastLower_positive
  obtain ⟨Lt, hLt⟩ : ∃ z : ℂ, z = (⟨L.re, t * L.im⟩ : ℂ) := ⟨_, rfl⟩
  obtain ⟨Wt, hWt⟩ : ∃ z : ℂ, z = (⟨W.re, t * W.im⟩ : ℂ) := ⟨_, rfl⟩
  rw [← hLt, ← hWt]
  have hLtre : Lt.re = L.re := by rw [hLt]
  have hWtre : Wt.re = W.re := by rw [hWt]
  have hLtim : Lt.im = t * L.im := by rw [hLt]
  have hWtim : Wt.im = t * W.im := by rw [hWt]
  have hLtn : ‖Lt‖ ≤ ‖L‖ := by rw [hLt]; exact outputLineNorm_le_aux ht L
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2' : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  unfold MixedFastPolygonOK at hσ ⊢
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, mul_zero] at hσ ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hσ
  have hs : 0 < s := h5
  have hLpos : 0 < L.re := by linarith
  have hacpos : 0 < W.re * L.re := mul_pos hWre hLpos
  have hbd : 0 < W.re * L.re + W.im * L.im := by
    have e : (W * (starRingEnd ℂ) L).re = W.re * L.re + W.im * L.im := by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [e] at hpos
    exact hpos
  have hPpos : 0 < W.re * L.re + t ^ 2 * (W.im * L.im) := by
    have := outputConvex_pos hacpos hbd ht2 ht2'
    nlinarith
  have hNpos : 0 < L.re * L.re + t ^ 2 * (L.im * L.im) := by
    have := mul_pos hLpos hLpos
    have := mul_nonneg ht2 (mul_self_nonneg L.im)
    linarith
  have hqe : (Wt / Lt).re =
      (W.re * L.re + t ^ 2 * (W.im * L.im)) / (L.re * L.re + t ^ 2 * (L.im * L.im)) := by
    rw [outputDivRe_aux, hWtre, hWtim, hLtre, hLtim]
    congr 1 <;> ring
  have hmulS : ∀ z : ℂ, (z * (s : ℂ)).re = z.re * s := by
    intro z
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hmulS2 : ∀ z : ℂ, (z * ((s : ℂ) + (s : ℂ))).re = z.re * (2 * s) := by
    intro z
    rw [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hLtre' : L.re ≤ ‖Lt‖ := by
    rw [← hLtre]
    exact Complex.re_le_norm Lt
  have hG1 : 0 < W.re * (L.re * L.re + L.im * L.im) - 2 * s * (W.re * L.re + W.im * L.im) := by
    have hN1 : 0 < L.re * L.re + L.im * L.im := by
      have := mul_pos hLpos hLpos
      have := mul_self_nonneg L.im
      linarith
    have h4' := h4
    rw [Complex.sub_re, hmulS2, outputDivRe_aux] at h4'
    exact (outputQuot_pos_iff _ _ _ _ hN1).1 h4'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hLf hLtre'
  · rw [hmulS, hqe]
    exact mul_pos (div_pos hPpos hNpos) hs
  · rw [hmulS, hqe]
    exact mul_pos (div_pos hPpos hNpos) hs
  · rw [Complex.sub_re, hmulS2, hqe, hWtre]
    have hG := outputG_pos_aux hWre hLpos hs.le (by linarith) ht2 ht2' hG1
    exact (outputQuot_pos_iff _ _ _ _ hNpos).2 hG
  · exact hs
  · exact hs
  · have hlog : Real.log (‖Lt‖ + 2) ≤ Real.log (‖L‖ + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog (div_nonneg (by norm_num) hf.le)) h7
  · have hlog : Real.log (‖Lt‖ + 2) ≤ Real.log (‖L‖ + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog (div_nonneg (by norm_num) hf.le)) h8
  · rw [hLtre]
    exact h9

/- Proof sketch. Put `σ := ((s : ℂ), (s : ℂ))`, `q := ((L, W), pt)`. Let `E` be the frozen polygon endpoint
(`mixedFast_polygon_frozen h`); it gives a solution `z'` for `q, σ` with `z' 2 1 = E (q, σ)`, and `z 2 1 = z' 2 1` by
`mixedFast_polygon_endpoint_eq h hpt hσ hσ hz hz'`. Let
`O := {r | MixedFastPolygonOK S r.1.1 r.1.2 σ ∧ r.2 ∈ mixedFastOuterBox S} ∩
  (mixedFastPolygonClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S)`, open
(`isOpen_mixedFastPolygonOK` composed with `r ↦ (r.1, σ)`, `isOpen_mixedFastClockParts`, the box is open), on which
`f := Function.uncurry P.output` (`P.analytic`, polygon clocks ⊆ `mixedFastClocks`) and `g := fun r => E (r, σ)`
(`mixedFast_polygon_frozen`, composed with `r ↦ (r, σ)`) are analytic. Let `x` be the coordinatewise real part of `q` and
`y` the imaginary part (as `mixedFastOverlapPoint 0 q` and `mixedFastOverlapImagPart q` in `Pending/FastOverlapAgree.lean`),
so `x + ((t : ℂ) * I) • y` has coordinates `⟨Re, t Im⟩` and `x + I • y = q`. Segment: for `t ∈ [0, 1]` the point lies in
`O` by `mixedFastPolygonClocks_line` (with `T = P.threshold / 2 > 0`, `K = P.offset / 2 ≥ 0`, `δ = 17`),
`mixedFastPolygonOK_line` (`hpos`; `Re W > P.threshold / 2 > 0` from `hclk`; `hLf`), and coordinatewise
`‖⟨Re w, t Im w⟩ - c‖ ≤ ‖w - c‖` for the real centres of the box. Real points: `x ∈ O`, so for real `s'` near `0` the real
point `r = x + (s' : ℂ) • y` lies in `O`; its clocks are real with `Re > P.threshold / 2`, hence straight
(`‖L'‖ = Re L' < 19 Re L'`); `P.straight_solution` gives a real-time solution `w` with `w 1 = P.output r.1 r.2`, and
`mixedFast_polygon_real h` (real offsets `σ`, `MixedFastPolygonOK` at `r`) gives `E (r, σ) = w 1` (through the frozen
solution at `r`). Conclude with `eq_of_imaginary_segment`. -/
/-- At polygon clocks with positive homogeneous action, the continued passage is the endpoint of the solution along the
polygon with symmetric real offsets. Source: `08-mixed.tex:261–303`. -/
theorem mixedFast_output_eq_polygon {S : MixedSpec} (h : S.damped = true) (P : MixedFastPassage S) {L W : ℂ}
    {pt : MixedCoefficientPoint S} (hclk : (L, W) ∈ mixedFastPolygonClocks (P.threshold / 2) (P.offset / 2) 17)
    (hpt : pt ∈ mixedFastOuterBox S) {s : ℝ} (hσ : MixedFastPolygonOK S L W ((s : ℂ), (s : ℂ)))
    (hpos : 0 < (W * (starRingEnd ℂ) L).re) (hLf : S.fastLower + 1 < L.re) {z : Fin 3 → ℝ → ℂ}
    (hz : MixedFastPolygonSolution S L W pt ((s : ℂ), (s : ℂ)) z) :
    P.output (L, W) pt = z 2 1 := by
  obtain ⟨E, hE_an, hE_ex⟩ := mixedFast_polygon_frozen h
  have hT : 0 < P.threshold / 2 := by linarith [P.offset_large, P.threshold_large]
  have hK : 0 ≤ P.offset / 2 := by linarith [P.offset_large]
  have hcl : P.threshold / 2 < L.re ∧ P.threshold / 2 < W.re := by
    simp only [mixedFastPolygonClocks, Set.mem_setOf_eq] at hclk
    exact ⟨hclk.1, hclk.2.1⟩
  have hWre : 0 < W.re := lt_trans hT hcl.2
  -- The overlap of the polygon clocks with the admissible offsets, a subset of `ℂ × ℂ`; the coefficient point is fixed.
  obtain ⟨O, hOdef⟩ : ∃ O : Set (ℂ × ℂ), O = mixedFastPolygonClocks (P.threshold / 2) (P.offset / 2) 17 ∩
      {c : ℂ × ℂ | MixedFastPolygonOK S c.1 c.2 ((s : ℂ), (s : ℂ))} := ⟨_, rfl⟩
  have hmem : ∀ c : ℂ × ℂ, c ∈ O ↔ c ∈ mixedFastPolygonClocks (P.threshold / 2) (P.offset / 2) 17 ∧
      MixedFastPolygonOK S c.1 c.2 ((s : ℂ), (s : ℂ)) := by
    intro c
    rw [hOdef]
    exact Iff.rfl
  have hO : IsOpen O := by
    rw [hOdef]
    refine IsOpen.inter (isOpen_mixedFastClockParts hT (P.offset / 2) 17).2 ?_
    have hcont : Continuous (fun c : ℂ × ℂ => (c, ((s : ℂ), (s : ℂ)))) := by fun_prop
    exact (isOpen_mixedFastPolygonOK S).preimage hcont
  -- Analyticity of the continued passage and of the frozen endpoint on `O`.
  have hpair : AnalyticOnNhd ℂ (fun c : ℂ × ℂ => (c, pt)) O :=
    AnalyticOnNhd.prod analyticOnNhd_id analyticOnNhd_const
  have hpair2 : AnalyticOnNhd ℂ (fun c : ℂ × ℂ => ((c, pt), ((s : ℂ), (s : ℂ)))) O :=
    AnalyticOnNhd.prod hpair analyticOnNhd_const
  have hfO : AnalyticOnNhd ℂ (fun c : ℂ × ℂ => P.output c pt) O :=
    P.analytic.comp hpair (fun c hc => ⟨Set.mem_union_right _ ((hmem c).1 hc).1, hpt⟩)
  have hgO : AnalyticOnNhd ℂ (fun c : ℂ × ℂ => E ((c, pt), ((s : ℂ), (s : ℂ)))) O :=
    hE_an.comp hpair2 (fun c hc => ⟨((hmem c).1 hc).2, hpt⟩)
  -- The real and imaginary parts of the clocks.
  obtain ⟨x, hx⟩ : ∃ x : ℂ × ℂ, x = ((L.re : ℂ), (W.re : ℂ)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ × ℂ, y = ((L.im : ℂ), (W.im : ℂ)) := ⟨_, rfl⟩
  have hline : ∀ t : ℝ, x + ((t : ℂ) * Complex.I) • y =
      ((⟨L.re, t * L.im⟩ : ℂ), (⟨W.re, t * W.im⟩ : ℂ)) := by
    intro t
    rw [hx, hy]
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp <;> ring
  have hI : x + Complex.I • y = (L, W) := by
    rw [hx, hy]
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + ((t : ℂ) * Complex.I) • y ∈ O := by
    intro t ht
    rw [hline t, hmem]
    exact ⟨outputPolyClocks_line_aux hT hK (by norm_num) hclk ht,
      outputPolyOK_line_aux hσ hpos hWre hLf ht⟩
  have hx0 : x ∈ O := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  -- Along real clocks the continued passage is the endpoint of the real-time solution.
  have hrealEq : ∀ c ∈ O, c.1.im = 0 → c.2.im = 0 →
      P.output c pt = E ((c, pt), ((s : ℂ), (s : ℂ))) := by
    intro c hc h1 h2
    obtain ⟨hcl', hok⟩ := (hmem c).1 hc
    have hcl2 : P.threshold / 2 < c.1.re ∧ P.threshold / 2 < c.2.re := by
      simp only [mixedFastPolygonClocks, Set.mem_setOf_eq] at hcl'
      exact ⟨hcl'.1, hcl'.2.1⟩
    have hc1 : 0 < c.1.re := by linarith [hcl2.1]
    have e1 : c.1 = ((c.1.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
    have hn1 : ‖c.1‖ = c.1.re := by
      calc ‖c.1‖ = ‖((c.1.re : ℝ) : ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) e1
        _ = c.1.re := Complex.norm_of_nonneg hc1.le
    have hstr : c ∈ mixedFastStraightClocks (P.threshold / 2) 17 := by
      show P.threshold / 2 < c.1.re ∧ ‖c.1‖ < (2 + 17) * c.1.re ∧ P.threshold / 2 < c.2.re
      refine ⟨hcl2.1, ?_, hcl2.2⟩
      rw [hn1]
      linarith
    obtain ⟨z0, hz0a, hz0b, hz0c⟩ := P.straight_solution c hstr pt hpt
    obtain ⟨zp, hzp, hzpE⟩ := hE_ex ((c, pt), ((s : ℂ), (s : ℂ))) hok hpt
    have hσr : (((s : ℂ), (s : ℂ)) : ℂ × ℂ).1.im = 0 ∧ (((s : ℂ), (s : ℂ)) : ℂ × ℂ).2.im = 0 :=
      ⟨by simp, by simp⟩
    have key := mixedFast_polygon_real h h1 h2 hpt hσr hok hzp z0 hz0a hz0c
    exact hz0b.symm.trans (key.symm.trans hzpE)
  have hcont : Continuous (fun s' : ℝ => x + ((s' : ℂ)) • y) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have h0O : (fun s' : ℝ => x + ((s' : ℂ)) • y) 0 ∈ O := by simpa using hx0
  have hevent : ∀ᶠ s' : ℝ in 𝓝 0, x + ((s' : ℂ)) • y ∈ O :=
    hcont.continuousAt (hO.mem_nhds h0O)
  have hreal : ∀ᶠ s' : ℝ in 𝓝 0,
      P.output (x + ((s' : ℂ)) • y) pt = E ((x + ((s' : ℂ)) • y, pt), ((s : ℂ), (s : ℂ))) := by
    filter_upwards [hevent] with s' hs'
    have him1 : (x + ((s' : ℂ)) • y).1.im = 0 := by
      rw [hx, hy]
      simp
    have him2 : (x + ((s' : ℂ)) • y).2.im = 0 := by
      rw [hx, hy]
      simp
    exact hrealEq _ hs' him1 him2
  have hres := eq_of_imaginary_segment hO hfO hgO hseg hreal
  rw [hI] at hres
  have hres' : P.output (L, W) pt = E (((L, W), pt), ((s : ℂ), (s : ℂ))) := hres
  obtain ⟨z', hz', hz'E⟩ := hE_ex (((L, W), pt), ((s : ℂ), (s : ℂ))) hσ hpt
  have hend := mixedFast_polygon_endpoint_eq h hpt hσ hσ hz hz'
  exact hres'.trans (hz'E.symm.trans hend.symm)

end Hilbert16.MixedLayers
