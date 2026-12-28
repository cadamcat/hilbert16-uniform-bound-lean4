import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# The anchoring loss across the thin rooms of a band

When the reference logarithm `L_j` of a band exceeds `(c/4) e^x / (1 + x)^(b+1)` for the leading
logarithm `x = L_σ` of a cutoff row, the band rate `Λ_j ≥ L_j / C` is exponentially large against
the leading rate `Λ_σ ≤ C x (1 + log x)^p`. The total vertical variation of the leading terms of the
row across at most `m` thin rooms, `m · 3 (ε + X) / Λ_j² · S e^{x+e} (1 + 2e) Λ_σ`, is then at most
`1/2 + G/2`, where `G` is the gap of the row against the band and `X ≤ C G (1 + log G)^p` is the
corresponding rate gap. All constants are uniform.
Source: `06-additive.tex:1458–1495`; `02-flags.tex:352–407,581–727`.
-/

namespace Hilbert16.AdditiveA

/-- For `0 ≤ e ≤ 1/10`, the product `exp e * (1 + 2 e)` is at most `2`. -/
private theorem band_exp_mul_le_two (e : ℝ) (he1 : e ≤ 1 / 10) :
    Real.exp e * (1 + 2 * e) ≤ 2 := by
  have h1 : -e + 1 ≤ Real.exp (-e) := by
    have := Real.add_one_le_exp (-e)
    linarith
  have h2 : Real.exp e * Real.exp (-e) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp e * (1 - e) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h1 (Real.exp_pos e).le
    have h' : Real.exp e * (-e + 1) = Real.exp e * (1 - e) := by ring
    linarith
  have h4 : Real.exp e * (1 + 2 * e) ≤ Real.exp e * (2 * (1 - e)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos e).le
  have h5 : Real.exp e * (2 * (1 - e)) = 2 * (Real.exp e * (1 - e)) := by ring
  linarith

/-- Factorwise comparison of a product of four nonnegative factors. -/
private theorem band_mul4_le {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℝ} (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂)
    (h₃ : 0 ≤ p₃) (h₄ : 0 ≤ p₄) (l₁ : p₁ ≤ q₁) (l₂ : p₂ ≤ q₂) (l₃ : p₃ ≤ q₃)
    (l₄ : p₄ ≤ q₄) :
    p₁ * p₂ * p₃ * p₄ ≤ q₁ * q₂ * q₃ * q₄ := by
  have hq₁ : 0 ≤ q₁ := h₁.trans l₁
  have hq₂ : 0 ≤ q₂ := h₂.trans l₂
  have hq₃ : 0 ≤ q₃ := h₃.trans l₃
  exact mul_le_mul (mul_le_mul (mul_le_mul l₁ l₂ h₂ hq₁) l₃ h₃ (mul_nonneg hq₁ hq₂)) l₄ h₄
    (mul_nonneg (mul_nonneg hq₁ hq₂) hq₃)

/-- The anchoring loss is at most `1/2 + G/2` beyond a uniform threshold of the leading logarithm.

Proof sketch. From `L_j / C ≤ Λ_j` and `Q := cσ/4 · e^x / (1 + x)^(bi+1) < L_j` (`Q > 0`):
`Λ_j > 0` and `1 / Λ_j² ≤ C² / Q² = 16 C² (1 + x)^(2 bi + 2) / (cσ² e^{2x})`. For `x ≥ 1`:
`1 + x ≤ 2x`, `1 + log x ≤ x` (`Real.log_le_sub_one_of_pos`), and, from `1 ≤ G ≤ (Sc + M) e^x`,
`1 ≤ 1 + log G ≤ K₂ x` with `K₂ := 2 + |log (Sc + M)|` (`Real.log_le_log`, `Real.log_mul`,
`Real.log_exp`); powers of bases `≥ 1` grow with the exponent (`pow_le_pow_right₀`), so `bi ≤ Bb`,
`pi ≤ pp` may be replaced by `Bb`, `pp`; `C ≤ M`; `e^{x+e} (1 + 2e) ≤ 2 e^x` for `0 ≤ e ≤ 1/10`.
Hence the left side is at most `A (Eb + M K₂^pp G x^pp) x^N₀ e^{-x}` with
`A := 96 mm Sc M³ 4^(Bb+1) / cσ²`, `N₀ := pp + 2 Bb + 3`. Take `Y ≥ 1` with
`(A (Eb + M K₂^pp) + 1) x^(N₀ + pp) e^{-x} ≤ 1/2` for `x ≥ Y`
(`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`, `Filter.eventually_atTop`); both parts are then
at most `1/2` and `G/2`. If `Λσ < 0` the left side is negative. -/
theorem band_anchor_loss_small (M cσ Sc Eb : ℝ) (hM : 0 < M) (hcσ : 0 < cσ) (hSc : 0 ≤ Sc)
    (hEb : 0 ≤ Eb) (mm Bb pp : ℕ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ (Cg e x Lj Λσ Λj X G : ℝ) (bi pi : ℕ),
      0 < Cg → Cg ≤ M → 0 ≤ e → e ≤ 1 / 10 → bi ≤ Bb → pi ≤ pp → Y ≤ x →
      cσ / 4 * Real.exp x / (1 + x) ^ (bi + 1) < Lj →
      Lj / Cg ≤ Λj →
      Λσ ≤ Cg * x * (1 + Real.log x) ^ pi →
      1 ≤ G → G ≤ (Sc + M) * Real.exp x →
      0 ≤ X → X ≤ Cg * G * (1 + Real.log G) ^ pi →
      (mm : ℝ) * (3 * (Eb + X) / Λj ^ 2 *
          (Sc * (Real.exp (x + e) * ((1 + 2 * e) * Λσ)))) ≤ 1 / 2 + G / 2 := by
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 2 + |Real.log (Sc + M)| := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ a : ℝ, a = 96 * (mm : ℝ) * Sc * M ^ 3 * 2 ^ (2 * Bb + 2) / cσ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ a : ℝ, a = A * Eb := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ b : ℝ, b = A * M * K₂ ^ pp := ⟨_, rfl⟩
  have hK₂2 : 2 ≤ K₂ := by
    rw [hK₂]; linarith [abs_nonneg (Real.log (Sc + M))]
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Nat.cast_nonneg _)) hSc) (pow_nonneg hM.le 3)) (by positivity)) (sq_nonneg _)
  have hα0 : 0 ≤ α := by rw [hα]; exact mul_nonneg hA0 hEb
  have hβ0 : 0 ≤ β := by
    rw [hβ]; exact mul_nonneg (mul_nonneg hA0 hM.le) (pow_nonneg (by linarith) _)
  have hδ : 0 < 1 / (2 * (α + β + 1)) := div_pos one_pos (by linarith)
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
      (pp + 2 * Bb + 3 + pp))).2 _ hδ)
  refine ⟨max 1 Y0, le_max_left _ _, ?_⟩
  intro Cg e x Lj Λσ Λj X G bi pi hCg hCgM he0 he1 hbi hpi hYx hQ hΛj hΛσ hG1 hGM hX0 hXG
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hYx
  have hY0x : Y0 ≤ x := le_trans (le_max_right _ _) hYx
  have hx0 : 0 < x := by linarith
  have hE : 0 < Real.exp x := Real.exp_pos x
  have hε : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have hε0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hT0 : x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x) < 1 / (2 * (α + β + 1)) :=
    hY0 x hY0x
  -- the reference bound on 1 / Λj²
  have hW0 : 0 < (1 + x) ^ (bi + 1) := pow_pos (by linarith) _
  have hQpos : 0 < cσ / 4 * Real.exp x / (1 + x) ^ (bi + 1) :=
    div_pos (mul_pos (div_pos hcσ (by norm_num)) hE) hW0
  have hLjpos : 0 < Lj := lt_trans hQpos hQ
  have hΛjge : cσ / 4 * Real.exp x / (1 + x) ^ (bi + 1) / M ≤ Λj := by
    rw [div_le_iff₀ hM]
    have h1 : Lj ≤ Λj * Cg := (div_le_iff₀ hCg).1 hΛj
    have h2 : Λj * Cg ≤ Λj * M :=
      mul_le_mul_of_nonneg_left hCgM (le_trans (div_nonneg hLjpos.le hCg.le) hΛj)
    linarith
  have hDpos : 0 < cσ / 4 * Real.exp x / (1 + x) ^ (bi + 1) / M := div_pos hQpos hM
  have hinv : 1 / Λj ^ 2 ≤ 1 / (cσ / 4 * Real.exp x / (1 + x) ^ (bi + 1) / M) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hDpos 2) (pow_le_pow_left₀ hDpos.le hΛjge 2)
  have hformula : 1 / (cσ / 4 * Real.exp x / (1 + x) ^ (bi + 1) / M) ^ 2
      = 16 * M ^ 2 * ((1 + x) ^ (bi + 1)) ^ 2 * Real.exp (-x) ^ 2 / cσ ^ 2 := by
    rw [Real.exp_neg]
    field_simp
    norm_num
  have hWle : (1 + x) ^ (bi + 1) ≤ (2 * x) ^ (Bb + 1) :=
    le_trans (pow_le_pow_left₀ (by linarith) (by linarith : 1 + x ≤ 2 * x) (bi + 1))
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * x) (by omega : bi + 1 ≤ Bb + 1))
  have hW2 : ((1 + x) ^ (bi + 1)) ^ 2 ≤ 2 ^ (2 * Bb + 2) * x ^ (2 * Bb + 2) := by
    have h := pow_le_pow_left₀ hW0.le hWle 2
    have h' : ((2 * x) ^ (Bb + 1)) ^ 2 = 2 ^ (2 * Bb + 2) * x ^ (2 * Bb + 2) := by ring
    linarith
  have hC1 : 1 / Λj ^ 2
      ≤ 16 * M ^ 2 * (2 ^ (2 * Bb + 2) * x ^ (2 * Bb + 2)) * Real.exp (-x) ^ 2 / cσ ^ 2 := by
    have h2 : 16 * M ^ 2 * ((1 + x) ^ (bi + 1)) ^ 2 * Real.exp (-x) ^ 2 / cσ ^ 2
        ≤ 16 * M ^ 2 * (2 ^ (2 * Bb + 2) * x ^ (2 * Bb + 2)) * Real.exp (-x) ^ 2 / cσ ^ 2 := by
      gcongr
    exact hinv.trans (hformula.le.trans h2)
  -- the leading rate
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogx : 1 + Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hx0]
  have hpowx : (1 + Real.log x) ^ pi ≤ x ^ pp :=
    le_trans (pow_le_pow_left₀ (by linarith) hlogx pi) (pow_le_pow_right₀ hx1 hpi)
  have hU0 : 0 ≤ M * x * x ^ pp := mul_nonneg (mul_nonneg hM.le hx0.le) (pow_nonneg hx0.le _)
  have hΛσU : Λσ ≤ M * x * x ^ pp :=
    le_trans hΛσ (mul_le_mul (mul_le_mul_of_nonneg_right hCgM hx0.le) hpowx
      (pow_nonneg (by linarith) _) (mul_nonneg hM.le hx0.le))
  -- the gap rate
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG1
  have hlogG0 : 0 ≤ 1 + Real.log G := by linarith [Real.log_nonneg hG1]
  have hlogG : Real.log G ≤ Real.log (Sc + M) + x := by
    have h1 := Real.log_le_log hG0 hGM
    rw [Real.log_mul (by linarith : (0 : ℝ) < Sc + M).ne' hE.ne', Real.log_exp] at h1
    exact h1
  have hLG : 1 + Real.log G ≤ K₂ * x := by
    have h3 : |Real.log (Sc + M)| ≤ |Real.log (Sc + M)| * x := by
      have h := mul_nonneg (abs_nonneg (Real.log (Sc + M))) (sub_nonneg.2 hx1)
      have h' : |Real.log (Sc + M)| * (x - 1) = |Real.log (Sc + M)| * x - |Real.log (Sc + M)| := by
        ring
      linarith
    have hKx : K₂ * x = 2 * x + |Real.log (Sc + M)| * x := by
      rw [hK₂]; ring
    have habs : Real.log (Sc + M) ≤ |Real.log (Sc + M)| := le_abs_self _
    linarith
  have hKx1 : 1 ≤ K₂ * x := by
    have h := mul_nonneg (sub_nonneg.2 hK₂2) hx0.le
    have h' : (K₂ - 2) * x = K₂ * x - 2 * x := by ring
    linarith
  have hpowG : (1 + Real.log G) ^ pi ≤ K₂ ^ pp * x ^ pp :=
    calc (1 + Real.log G) ^ pi ≤ (K₂ * x) ^ pi := pow_le_pow_left₀ hlogG0 hLG pi
      _ ≤ (K₂ * x) ^ pp := pow_le_pow_right₀ hKx1 hpi
      _ = K₂ ^ pp * x ^ pp := mul_pow K₂ x pp
  have hXM : X ≤ M * G * (K₂ ^ pp * x ^ pp) :=
    le_trans hXG (mul_le_mul (mul_le_mul_of_nonneg_right hCgM hG0.le) hpowG
      (pow_nonneg hlogG0 _) (mul_nonneg hM.le hG0.le))
  -- the exponential factor
  have hb : Real.exp (x + e) * (1 + 2 * e) ≤ 2 * Real.exp x := by
    rw [Real.exp_add]
    have h := mul_le_mul_of_nonneg_left (band_exp_mul_le_two e he1) hE.le
    calc Real.exp x * Real.exp e * (1 + 2 * e) = Real.exp x * (Real.exp e * (1 + 2 * e)) := by
          ring
      _ ≤ Real.exp x * 2 := h
      _ = 2 * Real.exp x := by ring
  have hb0 : 0 ≤ Real.exp (x + e) * (1 + 2 * e) :=
    mul_nonneg (Real.exp_pos _).le (by linarith)
  have ha0 : 0 ≤ 3 * (Eb + X) * Sc := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hSc
  have ha : 3 * (Eb + X) * Sc ≤ 3 * (Eb + M * G * (K₂ ^ pp * x ^ pp)) * Sc :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hSc
  -- the bound on the left side, with all constants collected in A
  have hid : (mm : ℝ) * (16 * M ^ 2 * (2 ^ (2 * Bb + 2) * x ^ (2 * Bb + 2)) * Real.exp (-x) ^ 2
        / cσ ^ 2) * (3 * (Eb + M * G * (K₂ ^ pp * x ^ pp)) * Sc) * (2 * Real.exp x * (M * x * x ^ pp))
      = A * (Eb + M * G * (K₂ ^ pp * x ^ pp)) * x ^ (pp + 2 * Bb + 3) * Real.exp (-x) := by
    rw [hA]
    linear_combination (96 * (mm : ℝ) * Sc * M ^ 3 * 2 ^ (2 * Bb + 2)
      * (Eb + M * G * (K₂ ^ pp * x ^ pp)) * x ^ (pp + 2 * Bb + 3) / cσ ^ 2 * Real.exp (-x)) * hε
  have hmc : 0 ≤ (mm : ℝ) * (1 / Λj ^ 2) * (3 * (Eb + X) * Sc) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) ha0
  have hmain : (mm : ℝ) * (1 / Λj ^ 2) * (3 * (Eb + X) * Sc)
      * ((Real.exp (x + e) * (1 + 2 * e)) * Λσ)
      ≤ A * (Eb + M * G * (K₂ ^ pp * x ^ pp)) * x ^ (pp + 2 * Bb + 3) * Real.exp (-x) := by
    refine le_trans ?_ hid.le
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛσU hb0) hmc) ?_
    exact band_mul4_le (Nat.cast_nonneg _) (by positivity) ha0 (mul_nonneg hb0 hU0) le_rfl hC1
      ha (mul_le_mul_of_nonneg_right hb hU0)
  -- the decay of the exponential factor, from the choice of Y
  have hεx : x ^ (pp + 2 * Bb + 3) * Real.exp (-x) ≤ x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) hε0
  have hTnn : 0 ≤ x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x) :=
    mul_nonneg (pow_nonneg hx0.le _) hε0
  have hTK : (α + β + 1) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (α + β + 1))).1 hT0
    have e1 : (α + β + 1) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
        = x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x) * (2 * (α + β + 1)) / 2 := by
      ring
    rw [e1]
    linarith
  have hαT : α * (x ^ (pp + 2 * Bb + 3) * Real.exp (-x)) ≤ 1 / 2 := by
    have h1 : α * (x ^ (pp + 2 * Bb + 3) * Real.exp (-x))
        ≤ α * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left hεx hα0
    have h2 : 0 ≤ β * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) := mul_nonneg hβ0 hTnn
    have e2 : (α + β + 1) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
        = α * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
          + β * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
          + x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x) := by
      ring
    linarith
  have hβT : β * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) ≤ 1 / 2 := by
    have h2 : 0 ≤ α * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) := mul_nonneg hα0 hTnn
    have e2 : (α + β + 1) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
        = α * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
          + β * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
          + x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x) := by
      ring
    linarith
  have hGβ : (β * G) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) ≤ G / 2 := by
    have h := mul_le_mul_of_nonneg_left hβT hG0.le
    have e1 : (β * G) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))
        = G * (β * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x))) := by ring
    have e2 : G / 2 = G * (1 / 2) := by ring
    rw [e1, e2]
    exact h
  have hfin : A * (Eb + M * G * (K₂ ^ pp * x ^ pp)) * x ^ (pp + 2 * Bb + 3) * Real.exp (-x)
      = α * (x ^ (pp + 2 * Bb + 3) * Real.exp (-x))
        + (β * G) * (x ^ (pp + 2 * Bb + 3 + pp) * Real.exp (-x)) := by
    rw [hα, hβ]; ring
  have hrw : (mm : ℝ) * (3 * (Eb + X) / Λj ^ 2 * (Sc * (Real.exp (x + e) * ((1 + 2 * e) * Λσ))))
      = (mm : ℝ) * (1 / Λj ^ 2) * (3 * (Eb + X) * Sc)
        * ((Real.exp (x + e) * (1 + 2 * e)) * Λσ) := by
    ring
  rw [hrw]
  refine le_trans hmain (le_trans hfin.le ?_)
  linarith [hαT, hGβ]
end Hilbert16.AdditiveA
