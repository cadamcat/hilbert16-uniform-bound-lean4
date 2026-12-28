import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.MinMax
/-!
# The side inequalities of the cuts at shifted clocks
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The product bound used for the first side inequality: the mixed term of the left side is at most
`(A₀ m + δ) Λ / 4096`, using `K₀ σ ≤ 1/64`, `θ ≤ δ` and `σ ≤ 1/64`. -/
private theorem side_scale {K₀ A₀ θ δ m Λ σ : ℝ} (hK₀σ : K₀ * σ ≤ 1 / 64) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 64) (hA₀ : 0 ≤ A₀) (hθ : θ ≤ δ) (hδ : 0 ≤ δ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hΛ0 : 0 ≤ Λ) :
    (K₀ * A₀ + θ) * (σ * m * Λ / 64) ≤ (A₀ * m + δ) * Λ / 4096 := by
  have hAmΛ0 : 0 ≤ A₀ * m * Λ := mul_nonneg (mul_nonneg hA₀ hm0) hΛ0
  have hσmΛ0 : 0 ≤ σ * m * Λ := mul_nonneg (mul_nonneg hσ.le hm0) hΛ0
  have hσm : σ * m ≤ 1 / 64 := le_trans (mul_le_of_le_one_right hσ.le hm1) hσ1
  have p1 : K₀ * σ * (A₀ * m * Λ) ≤ 1 / 64 * (A₀ * m * Λ) :=
    mul_le_mul_of_nonneg_right hK₀σ hAmΛ0
  have p3 : θ * (σ * m * Λ) ≤ δ * (σ * m * Λ) := mul_le_mul_of_nonneg_right hθ hσmΛ0
  have p4 : δ * (σ * m * Λ) ≤ δ * (1 / 64 * Λ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσm hΛ0) hδ
  linarith only [p1, p3, p4]

/-- The second side inequality `2 K' Wr ≤ Lr`, from `K' ≤ 2 K₀ + 4`, `K₀ σ ≤ 1/64`, `σ ≤ 1/64`
and the lower bound `Λ ≥ (8 K₀ + 36)(R + 1)`. -/
private theorem side_part2 {K₀ K' σ m Λ R Lr Wr : ℝ} (hK₀ : 1 ≤ K₀) (hK₀σ : K₀ * σ ≤ 1 / 64)
    (hσ1 : σ ≤ 1 / 64) (hK' : K' ≤ 2 * K₀ + 4) (hW0 : 0 ≤ Wr) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hR : 0 ≤ R) (hΛ0 : 0 ≤ Λ) (hΛ3 : (8 * K₀ + 36) * (R + 1) ≤ Λ)
    (hLr : 3 / 4 * Λ - R - 1 ≤ Lr) (hWr : Wr ≤ σ * m * Λ / 64 + R + 1) :
    2 * K' * Wr ≤ Lr := by
  have hR1 : 0 ≤ R + 1 := by linarith only [hR]
  have hK₀0 : 0 ≤ K₀ := by linarith only [hK₀]
  have h2a : 2 * K' * Wr ≤ (4 * K₀ + 8) * Wr := by
    linarith only [mul_nonneg (sub_nonneg.2 hK') hW0]
  have h2b : (4 * K₀ + 8) * Wr ≤ (4 * K₀ + 8) * (σ * m * Λ / 64 + R + 1) :=
    mul_le_mul_of_nonneg_left hWr (by linarith only [hK₀0])
  have hkσ : (4 * K₀ + 8) * σ ≤ 3 / 16 := by linarith only [hK₀σ, hσ1]
  have hmΛ0 : 0 ≤ m * Λ := mul_nonneg hm0 hΛ0
  have hmΛ : m * Λ ≤ Λ := mul_le_of_le_one_left hΛ0 hm1
  have h2c : (4 * K₀ + 8) * σ * (m * Λ) ≤ 3 / 16 * (m * Λ) :=
    mul_le_mul_of_nonneg_right hkσ hmΛ0
  have hC9 : (4 * K₀ + 9) * (R + 1) ≤ 765 / 1024 * Λ := by
    linarith only [mul_nonneg hR1 hK₀0, hΛ3, hR1]
  linarith only [h2a, h2b, h2c, hmΛ, hC9, hLr]

/-- The first side inequality `(K₀ A₀ + θ) Wr ≤ (A₀ - N + δ) Lr`, in the two cases `A₀ ≤ 2N` and
`2N ≤ A₀`. -/
private theorem side_part1 {K₀ N A₀ θ δ m Λ R Lr Wr σ : ℝ} (hσ : 0 < σ) (hK₀ : 1 ≤ K₀)
    (hK₀σ : K₀ * σ ≤ 1 / 64) (hσ1 : σ ≤ 1 / 64) (hN : 0 < N) (hδ : 0 < δ) (hδN : δ ≤ N / 4)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hNm : N * m ≤ 4 * δ)
    (hA₀lo : N - δ / 2 ≤ A₀) (hA₀hi : A₀ ≤ N + 1) (hR : 0 ≤ R) (hΛ0 : 0 ≤ Λ)
    (hΛ1 : 4 * (K₀ * (N + 2) + 9) * (R + 1) ≤ Λ)
    (hΛ2 : 4 * (K₀ * (N + 2) + 9) * (R + 1) ≤ δ * Λ)
    (hLr : 3 / 4 * Λ - R - 1 ≤ Lr) (hWr : Wr ≤ σ * m * Λ / 64 + R + 1) :
    (K₀ * A₀ + θ) * Wr ≤ (A₀ - N + δ) * Lr := by
  have hA₀nonneg : 0 ≤ A₀ := by linarith only [hA₀lo, hδN, hN]
  have hK₀0 : 0 ≤ K₀ := by linarith only [hK₀]
  have hR1 : 0 ≤ R + 1 := by linarith only [hR]
  have hKA : 0 ≤ K₀ * A₀ := mul_nonneg hK₀0 hA₀nonneg
  have hKAθ : 0 ≤ K₀ * A₀ + θ := by linarith only [hKA, hθ0]
  have hKN : 0 ≤ K₀ * N := mul_nonneg hK₀0 hN.le
  have hC8 : 8 * K₀ + 36 ≤ 4 * (K₀ * (N + 2) + 9) := by linarith only [hKN]
  have hC11 : 11 ≤ K₀ * (N + 2) + 9 := by linarith only [hKN, hK₀]
  have hCpos : 0 < 4 * (K₀ * (N + 2) + 9) := by linarith only [hC11]
  have hY0 : 0 ≤ 3 / 4 * Λ - R - 1 := by
    linarith only [hΛ1, mul_le_mul_of_nonneg_right hC11 hR1, hR]
  have hWT : (K₀ * A₀ + θ) * Wr ≤ (K₀ * A₀ + θ) * (σ * m * Λ / 64 + R + 1) :=
    mul_le_mul_of_nonneg_left hWr hKAθ
  have hTσ : (K₀ * A₀ + θ) * (σ * m * Λ / 64) ≤ (A₀ * m + δ) * Λ / 4096 :=
    side_scale hK₀σ hσ hσ1 hA₀nonneg hθ hδ.le hm0 hm1 hΛ0
  have hAδ : 0 ≤ A₀ - N + δ := by linarith only [hA₀lo, hδ]
  have hs1 : (A₀ - N + δ) * (3 / 4 * Λ - R - 1) ≤ (A₀ - N + δ) * Lr :=
    mul_le_mul_of_nonneg_left hLr hAδ
  rcases le_total A₀ (2 * N) with hA | hA
  · -- case A₀ ≤ 2N: then A₀ m ≤ 8δ, and the slack A₀ - N + δ is at least δ/2
    have hA8 : A₀ * m ≤ 8 * δ := by
      linarith only [mul_le_mul_of_nonneg_right hA hm0, hNm]
    have hA8Λ : A₀ * m * Λ ≤ 8 * δ * Λ := mul_le_mul_of_nonneg_right hA8 hΛ0
    have hδ2 : δ / 2 ≤ A₀ - N + δ := by linarith only [hA₀lo]
    have hs2 : δ / 2 * (3 / 4 * Λ - R - 1) ≤ (A₀ - N + δ) * (3 / 4 * Λ - R - 1) :=
      mul_le_mul_of_nonneg_right hδ2 hY0
    have hc0 : K₀ * A₀ + θ + δ / 2 ≤ 1527 / 1024 * (K₀ * (N + 2) + 9) := by
      linarith only [mul_le_mul_of_nonneg_left hA₀hi hK₀0,
        mul_nonneg (sub_nonneg.2 hK₀) hN.le, hθ, hδN, hN, hK₀]
    have hc1 : (K₀ * A₀ + θ + δ / 2) * (R + 1) ≤ 1527 / 4096 * (δ * Λ) := by
      linarith only [mul_le_mul_of_nonneg_right hc0 hR1, hΛ2]
    linarith only [hWT, hTσ, hA8Λ, hs2, hs1, hc1]
  · -- case 2N ≤ A₀: the slack A₀ - N + δ is at least A₀/2 + δ
    have hAB : A₀ / 2 + δ ≤ A₀ - N + δ := by linarith only [hA]
    have hs2 : (A₀ / 2 + δ) * (3 / 4 * Λ - R - 1) ≤ (A₀ - N + δ) * (3 / 4 * Λ - R - 1) :=
      mul_le_mul_of_nonneg_right hAB hY0
    have hAmΛ : A₀ * m * Λ ≤ A₀ * Λ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA₀nonneg hm1) hΛ0
    have hcR0 : 0 ≤ K₀ * A₀ + θ + A₀ / 2 + δ := by
      linarith only [hKA, hθ0, hA₀nonneg, hδ]
    have hcΛlow : 37 / 100 * A₀ + 7 / 10 * δ ≤ 3 / 8 * A₀ + 3 / 4 * δ - (A₀ + δ) / 4096 := by
      linarith only [hA₀nonneg, hδ]
    have hcΛ0 : 0 ≤ 3 / 8 * A₀ + 3 / 4 * δ - (A₀ + δ) / 4096 := by
      linarith only [hcΛlow, hA₀nonneg, hδ]
    have hcRle : K₀ * A₀ + θ + A₀ / 2 + δ ≤
        (8 * K₀ + 36) * (3 / 8 * A₀ + 3 / 4 * δ - (A₀ + δ) / 4096) := by
      linarith only [mul_le_mul_of_nonneg_left hcΛlow hK₀0, mul_nonneg hK₀0 hA₀nonneg,
        mul_nonneg hK₀0 hδ.le, hcΛlow, hθ, hA₀nonneg, hδ]
    have hkey : 4 * (K₀ * (N + 2) + 9) * ((K₀ * A₀ + θ + A₀ / 2 + δ) * (R + 1)) ≤
        4 * (K₀ * (N + 2) + 9) * ((3 / 8 * A₀ + 3 / 4 * δ - (A₀ + δ) / 4096) * Λ) := by
      have h1 := mul_le_mul_of_nonneg_left hΛ1 hcR0
      have h2 := mul_le_mul_of_nonneg_right hcRle hΛ0
      have h3 := mul_le_mul_of_nonneg_right hC8 (mul_nonneg hcΛ0 hΛ0)
      linarith only [h1, h2, h3]
    have key : (K₀ * A₀ + θ + A₀ / 2 + δ) * (R + 1) ≤
        (3 / 8 * A₀ + 3 / 4 * δ - (A₀ + δ) / 4096) * Λ :=
      le_of_mul_le_mul_left hkey hCpos
    linarith only [hWT, hTσ, hAmΛ, key, hs2, hs1]

/- Proof sketch. Put `δ := min ε N / 4 > 0`, `m := min 1 (ε/N) ∈ (0, 1]`, `Λ := AL Zi ≥ 0`. From the hypotheses,
`Lr ≥ (3/4) Λ - R - 1` (`m ≤ 1`) and `Wr ≤ σ m Λ/64 + R + 1`. Note `0 < A₀` (`A₀ ≥ N - δ/2 ≥ 7N/8`) and
`A₀ ≤ N + 1` (`1/q ≤ 1`). (2) `2 K' Wr ≤ 2 (2 K₀ + 4)(σ m Λ/64 + R + 1) ≤ Λ/256 + (4 K₀ + 8)(R + 1)` (`K₀ σ ≤ 1/64`,
`σ ≤ 1/64`, `m ≤ 1`) `≤ (3/4) Λ - R - 1` by `hΛ`. (1) `(K₀ A₀ + θ) σ m Λ/64 ≤ (A₀ m/4096 + δ/4096) Λ` (`K₀ σ ≤ 1/64`,
`θ ≤ δ`, `σ ≤ 1/64`). Case `A₀ ≤ 2N`: `A₀ m ≤ 2 min N ε = 8 δ`, and `A₀ - N + δ ≥ δ/2`, so the right side is at least
`(δ/2)((3/4) Λ - R - 1)`; conclude with `hΛ` (`Λ ≥ 4 (K₀ (N + 2) + 9)(R + 1)/δ`). Case `A₀ > 2N`: `A₀ - N + δ ≥ A₀/2 + δ`,
`A₀ m ≤ A₀`; the right side is at least `(A₀/2 + δ)((3/4) Λ - R - 1)`; conclude with `hΛ`
(`Λ ≥ 4 (K₀ + 3)(R + 1)`). `nlinarith` after supplying the products `A₀ * Λ`, `δ * Λ`, `A₀ * (R + 1)`. -/
/-- The two side inequalities of the cuts `(A₀, θ, K')` at a clock pair within `1` of a fringe pair, from the side
facts of the fringe pair and a lower bound on the leading real scale. -/
theorem small_side_shift {AL σ K₀ K' N ε A₀ θ q Zi R Lr Wr Lr₀ Wr₀ : ℝ} (hAL : 0 < AL) (hσ : 0 < σ)
    (hK₀ : 1 ≤ K₀) (hK₀σ : K₀ * σ ≤ 1 / 64) (hσ1 : σ ≤ 1 / 64) (hK'0 : 0 ≤ K') (hK' : K' ≤ 2 * K₀ + 4)
    (hN : 0 < N) (hε : 0 < ε) (hq : 1 ≤ q) (hA₀lo : N - min ε N / 4 / 2 ≤ A₀) (hA₀hi : A₀ ≤ N + 1 / q)
    (hθ0 : 0 < θ) (hθ : θ ≤ min ε N / 4) (hR : 0 ≤ R) (hZi : 0 ≤ Zi)
    (hΛ : 4 * (K₀ * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N) ≤ AL * Zi)
    (hL₀ : AL * Zi * (1 - min 1 (ε / N) / 4) - R ≤ Lr₀) (hW₀ : Wr₀ ≤ AL * σ * min 1 (ε / N) / 64 * Zi + R)
    (hLs : Lr₀ - 1 ≤ Lr) (hWs : Wr ≤ Wr₀ + 1) (hW0 : 0 ≤ Wr) :
    (K₀ * A₀ + θ) * Wr ≤ (A₀ - N + min ε N / 4) * Lr ∧ 2 * K' * Wr ≤ Lr := by
  have hM : 0 < min ε N := lt_min hε hN
  have hδ : 0 < min ε N / 4 := div_pos hM (by norm_num)
  have hδN : min ε N / 4 ≤ N / 4 := by linarith only [min_le_right ε N]
  have hm0 : 0 ≤ min 1 (ε / N) := le_min zero_le_one (div_nonneg hε.le hN.le)
  have hm1 : min 1 (ε / N) ≤ 1 := min_le_left _ _
  have hNm : N * min 1 (ε / N) ≤ 4 * (min ε N / 4) := by
    have h1 : min 1 (ε / N) * N ≤ ε := (le_div_iff₀ hN).mp (min_le_right _ _)
    have h2 : N * min 1 (ε / N) ≤ N := mul_le_of_le_one_right hN.le hm1
    have h3 : N * min 1 (ε / N) ≤ ε := by rw [mul_comm]; exact h1
    have h4 : N * min 1 (ε / N) ≤ min ε N := le_min h3 h2
    linarith only [h4]
  have hΛ0 : 0 ≤ AL * Zi := mul_nonneg hAL.le hZi
  have hK₀0 : 0 ≤ K₀ := by linarith only [hK₀]
  have hR1 : 0 ≤ R + 1 := by linarith only [hR]
  have hX0 : 0 ≤ 4 * (K₀ * (N + 2) + 9) * (R + 1) := by
    have h1 : 0 ≤ K₀ * (N + 2) := mul_nonneg hK₀0 (by linarith only [hN])
    apply mul_nonneg
    · linarith only [h1]
    · exact hR1
  -- Λ ≥ X and δ Λ ≥ X, where X = 4 (K₀(N+2)+9)(R+1); both follow from hΛ
  have hΛ1 : 4 * (K₀ * (N + 2) + 9) * (R + 1) ≤ AL * Zi := by
    have h1 : 4 * (K₀ * (N + 2) + 9) * (R + 1) ≤
        4 * (K₀ * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N) := by
      apply le_mul_of_one_le_right hX0
      have : 0 ≤ 4 / min ε N := div_nonneg (by norm_num) hM.le
      linarith only [this]
    linarith only [h1, hΛ]
  have hΛ2 : 4 * (K₀ * (N + 2) + 9) * (R + 1) ≤ min ε N / 4 * (AL * Zi) := by
    have h1 : min ε N / 4 * (4 * (K₀ * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) ≤
        min ε N / 4 * (AL * Zi) :=
      mul_le_mul_of_nonneg_left hΛ (div_nonneg hM.le (by norm_num))
    have key : min ε N / 4 * (4 / min ε N) = 1 := by
      field_simp
    have h2 : min ε N / 4 * (4 * (K₀ * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) =
        4 * (K₀ * (N + 2) + 9) * (R + 1) * (min ε N / 4) +
          4 * (K₀ * (N + 2) + 9) * (R + 1) * (min ε N / 4 * (4 / min ε N)) := by ring
    rw [key] at h2
    linarith only [h1, h2, mul_nonneg hX0 hδ.le]
  have hC8 : 8 * K₀ + 36 ≤ 4 * (K₀ * (N + 2) + 9) := by
    linarith only [mul_nonneg hK₀0 hN.le]
  have hΛ3 : (8 * K₀ + 36) * (R + 1) ≤ AL * Zi :=
    le_trans (mul_le_mul_of_nonneg_right hC8 hR1) hΛ1
  have hLr : 3 / 4 * (AL * Zi) - R - 1 ≤ Lr := by
    have hmΛ : min 1 (ε / N) * (AL * Zi) ≤ AL * Zi := mul_le_of_le_one_left hΛ0 hm1
    linarith only [hL₀, hLs, hmΛ]
  have hWr : Wr ≤ σ * min 1 (ε / N) * (AL * Zi) / 64 + R + 1 := by
    linarith only [hWs, hW₀]
  have hA₀hi' : A₀ ≤ N + 1 := by
    have h1 : 1 / q ≤ 1 := (div_le_one (by linarith only [hq] : (0:ℝ) < q)).mpr hq
    linarith only [h1, hA₀hi]
  refine ⟨side_part1 hσ hK₀ hK₀σ hσ1 hN hδ hδN hθ0.le hθ hm0 hm1 hNm hA₀lo hA₀hi' hR hΛ0
    hΛ1 hΛ2 hLr hWr, ?_⟩
  exact side_part2 hK₀ hK₀σ hσ1 hK' hW0 hm0 hm1 hR hΛ0 hΛ3 hLr hWr

end Hilbert16.MixedLayers
