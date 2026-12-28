import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
/-!
# Small-slope clocks near a center with margins
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Expansion of `Re (W conj L)` about a centre `(W₀, L₀)`: the centre term and three error terms. -/
private lemma clocksCenter_re_mul_conj_expand (W₀ L₀ W L : ℂ) :
    (W * (starRingEnd ℂ) L).re =
      (W₀ * (starRingEnd ℂ) L₀).re + ((W - W₀) * (starRingEnd ℂ) L₀).re +
        (W₀ * (starRingEnd ℂ) (L - L₀)).re + ((W - W₀) * (starRingEnd ℂ) (L - L₀)).re := by
  have h : W * (starRingEnd ℂ) L =
      W₀ * (starRingEnd ℂ) L₀ + (W - W₀) * (starRingEnd ℂ) L₀ +
        W₀ * (starRingEnd ℂ) (L - L₀) + (W - W₀) * (starRingEnd ℂ) (L - L₀) := by
    simp only [map_sub]
    ring
  rw [h]
  simp only [Complex.add_re]

/-- Lower bound for `Re (W conj L)` when `‖L - L₀‖ ≤ r` and `‖W - W₀‖ ≤ r`: the centre value minus the
two cross terms and the product of the errors. -/
private lemma clocksCenter_re_mul_conj_lower {r : ℝ} (hr : 0 ≤ r) (W₀ L₀ W L : ℂ)
    (hL : ‖L - L₀‖ ≤ r) (hW : ‖W - W₀‖ ≤ r) :
    (W₀ * (starRingEnd ℂ) L₀).re - r * ‖L₀‖ - ‖W₀‖ * r - r * r ≤ (W * (starRingEnd ℂ) L).re := by
  rw [clocksCenter_re_mul_conj_expand W₀ L₀ W L]
  have e1 : ‖(W - W₀) * (starRingEnd ℂ) L₀‖ ≤ r * ‖L₀‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  have e2 : ‖W₀ * (starRingEnd ℂ) (L - L₀)‖ ≤ ‖W₀‖ * r := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
  have e3 : ‖(W - W₀) * (starRingEnd ℂ) (L - L₀)‖ ≤ r * r := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hW hL (norm_nonneg _) hr
  have h1 := abs_le.mp ((Complex.abs_re_le_norm _).trans e1)
  have h2 := abs_le.mp ((Complex.abs_re_le_norm _).trans e2)
  have h3 := abs_le.mp ((Complex.abs_re_le_norm _).trans e3)
  linarith [h1.1, h2.1, h3.1]

/-- A point within `r` of a centre has norm within `r` of the centre norm. -/
private lemma clocksCenter_norm_within {r : ℝ} (L₀ L : ℂ) (h : ‖L - L₀‖ ≤ r) :
    ‖L₀‖ - r ≤ ‖L‖ ∧ ‖L‖ ≤ ‖L₀‖ + r := by
  have h' := abs_le.mp ((abs_norm_sub_norm_le L L₀).trans h)
  constructor <;> linarith [h'.1, h'.2]

/-- A point within `r` of a centre has real part within `r` of the centre real part. -/
private lemma clocksCenter_re_within {r : ℝ} (L₀ L : ℂ) (h : ‖L - L₀‖ ≤ r) :
    L₀.re - r ≤ L.re ∧ L.re ≤ L₀.re + r := by
  have h' := abs_le.mp ((Complex.abs_re_le_norm (L - L₀)).trans h)
  rw [Complex.sub_re] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- For `0 < p ≤ a + r` with `a ≥ 64` and `r ≤ 1`: `log p + 1 ≤ log a + 2`, since `p ≤ 2a` and `log 2 ≤ 1`. -/
private lemma clocksCenter_log_le {a p r : ℝ} (ha : 64 ≤ a) (hr1 : r ≤ 1) (hp : 0 < p)
    (hpa : p ≤ a + r) : Real.log p + 1 ≤ Real.log a + 2 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hp2 : p ≤ 2 * a := by linarith
  have hmono := Real.log_le_log hp hp2
  rw [Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (show (0:ℝ) < a by linarith).ne'] at hmono
  linarith

/-- Clocks within `1/2` of a center with margins lie in the small-slope clocks with `δ = 1`, and clocks within `1` of it
lie in those with half the threshold and offset and `δ = 17`. The center margins: real parts above `2T + 2`, the
offset clause with `2K` and `log ‖L₀‖ + 2`, `Re (W₀ conj L₀) ≥ -‖L₀‖/8`, the damping clause with `4K`, and
`2 ‖W₀‖ + 4 ≤ σ ‖L₀‖`, `2 Re W₀ + 4 ≤ σ Re L₀`. Source: `08-mixed.tex:261–290`. -/
theorem small_clocks_of_center {T K : ℝ} {L₀ W₀ L W : ℂ} (hσ1 : mixedSmallSlope S ≤ 1) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hL₀ : 64 ≤ ‖L₀‖) (hLre : 2 * T + 2 ≤ L₀.re) (hWre : 2 * T + 2 ≤ W₀.re)
    (hKL : 2 * K * (Real.log ‖L₀‖ + 2) ≤ L₀.re)
    (hpol : -(‖L₀‖ / 8) ≤ (W₀ * (starRingEnd ℂ) L₀).re)
    (hdamp : 4 * K * (Real.log ‖L₀‖ + 2) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re)
    (hWn : 2 * ‖W₀‖ + 4 ≤ mixedSmallSlope S * ‖L₀‖) (hWr : 2 * W₀.re + 4 ≤ mixedSmallSlope S * L₀.re) :
    (‖L - L₀‖ < 1 / 2 → ‖W - W₀‖ < 1 / 2 → (L, W) ∈ mixedSmallClocks S T K 1) ∧
      (‖L - L₀‖ ≤ 1 → ‖W - W₀‖ ≤ 1 → (L, W) ∈ mixedSmallClocks S (T / 2) (K / 2) 17) := by
  have hσ0 : 0 ≤ mixedSmallSlope S := by
    unfold mixedSmallSlope
    positivity
  have hLnn : 0 ≤ ‖L‖ := norm_nonneg _
  have hWnn : 0 ≤ ‖W‖ := norm_nonneg _
  have hbn : 0 ≤ ‖W₀‖ := norm_nonneg _
  have hbc : W₀.re ≤ ‖W₀‖ := Complex.re_le_norm W₀
  have hc4 : 4 ≤ W₀.re := by linarith
  have he4 : 4 ≤ L₀.re := by linarith
  have hlogA : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ (‖L₀‖ - 64) * (W₀.re - 4) := mul_nonneg (by linarith) (by linarith)
  refine ⟨fun hL hW => ?_, fun hL hW => ?_⟩
  · -- Part 1: `δ = 1`, radius `1/2`, plain `T`, `K`.
    have hLd : ‖L - L₀‖ ≤ 1 / 2 := hL.le
    have hWd : ‖W - W₀‖ ≤ 1 / 2 := hW.le
    obtain ⟨hp1, hp2⟩ := clocksCenter_norm_within L₀ L hLd
    obtain ⟨hq1, hq2⟩ := clocksCenter_norm_within W₀ W hWd
    obtain ⟨hx1, hx2⟩ := clocksCenter_re_within L₀ L hLd
    obtain ⟨hy1, hy2⟩ := clocksCenter_re_within W₀ W hWd
    have hlog : Real.log ‖L‖ + 1 ≤ Real.log ‖L₀‖ + 2 :=
      clocksCenter_log_le hL₀ (by norm_num) (by linarith) hp2
    have hcorr := clocksCenter_re_mul_conj_lower (by norm_num) W₀ L₀ W L hLd hWd
    have hKlog : K * (Real.log ‖L‖ + 1) ≤ K * (Real.log ‖L₀‖ + 2) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have hu : K * (Real.log ‖L‖ + 1) * ‖W‖ ≤ K * (Real.log ‖L₀‖ + 2) * (2 * ‖W₀‖) :=
      mul_le_mul hKlog (by linarith) hWnn (mul_nonneg (by linarith) (by linarith))
    have hcc : (‖L₀‖ - 1 / 2) * (W₀.re - 1 / 2) ≤ ‖L‖ * W.re :=
      mul_le_mul hp1 hy1 (by linarith) hLnn
    have hσL : mixedSmallSlope S * (‖L₀‖ - 1 / 2) ≤ mixedSmallSlope S * ‖L‖ :=
      mul_le_mul_of_nonneg_left hp1 hσ0
    have hσx : mixedSmallSlope S * (L₀.re - 1 / 2) ≤ mixedSmallSlope S * L.re :=
      mul_le_mul_of_nonneg_left hx1 hσ0
    simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_setOf_eq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · -- Part 2: `δ = 17`, radius `1`, threshold `T/2`, offset `K/2`.
    have hLd : ‖L - L₀‖ ≤ 1 := hL
    have hWd : ‖W - W₀‖ ≤ 1 := hW
    obtain ⟨hp1, hp2⟩ := clocksCenter_norm_within L₀ L hLd
    obtain ⟨hq1, hq2⟩ := clocksCenter_norm_within W₀ W hWd
    obtain ⟨hx1, hx2⟩ := clocksCenter_re_within L₀ L hLd
    obtain ⟨hy1, hy2⟩ := clocksCenter_re_within W₀ W hWd
    have hlog : Real.log ‖L‖ + 1 ≤ Real.log ‖L₀‖ + 2 :=
      clocksCenter_log_le hL₀ (by norm_num) (by linarith) hp2
    have hcorr := clocksCenter_re_mul_conj_lower (by norm_num) W₀ L₀ W L hLd hWd
    have hKlog : K / 2 * (Real.log ‖L‖ + 1) ≤ K / 2 * (Real.log ‖L₀‖ + 2) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have hu : K / 2 * (Real.log ‖L‖ + 1) * ‖W‖ ≤ K / 2 * (Real.log ‖L₀‖ + 2) * (2 * ‖W₀‖) :=
      mul_le_mul hKlog (by linarith) hWnn (mul_nonneg (by linarith) (by linarith))
    have hcc : (‖L₀‖ - 1) * (W₀.re - 1) ≤ ‖L‖ * W.re :=
      mul_le_mul hp1 hy1 (by linarith) hLnn
    have hσL : mixedSmallSlope S * (‖L₀‖ - 1) ≤ mixedSmallSlope S * ‖L‖ :=
      mul_le_mul_of_nonneg_left hp1 hσ0
    have hσx : mixedSmallSlope S * (L₀.re - 1) ≤ mixedSmallSlope S * L.re :=
      mul_le_mul_of_nonneg_left hx1 hσ0
    simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_setOf_eq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith

end Hilbert16.MixedLayers
