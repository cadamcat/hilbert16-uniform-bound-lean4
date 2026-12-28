import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Exponent bookkeeping of the neighbouring-bin estimates

Two elementary absorptions. On the leading band the omitted charges carry `(6 D)^{⌊N_p/ω⌋ - 1}` with `D = e^{-Λ}`,
`Λ ≥ log 16`, and `N_p = ⌊ε t⌋ + 1`, `t = 2^p`; this pays a polynomial in `t` and `exp (a · cost)` whenever the cost
is at most `B t K (K + Λ/ω)`. On the ratio band the truncation carries `2^{-⌊γ t⌋}`, which pays a polynomial in `t` and
`exp (a z)` for `z ≤ 4 t`. Source: `08-mixed.tex:1032–1048,1185–1222`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- A power of `t` against `exp (-(a t))`. -/
private theorem nba_pow_mul_exp_le (L : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ L * Real.exp (-(a * t)) ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by
  have hx : 0 ≤ a / 2 * t := by positivity
  have hfac : (0 : ℝ) < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have h1 : (a / 2 * t) ^ L / (Nat.factorial L : ℝ) ≤ Real.exp (a / 2 * t) :=
    Real.pow_div_factorial_le_exp (a / 2 * t) hx L
  have h2 : (a / 2 * t) ^ L ≤ (Nat.factorial L : ℝ) * Real.exp (a / 2 * t) := by
    rw [div_le_iff₀ hfac] at h1
    linarith
  have h3 : t ^ L = (a / 2 * t) ^ L * (2 / a) ^ L := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hpos : (0 : ℝ) ≤ (2 / a) ^ L := by positivity
  have h4 : t ^ L ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by
    rw [h3]
    calc (a / 2 * t) ^ L * (2 / a) ^ L ≤ ((Nat.factorial L : ℝ) * Real.exp (a / 2 * t)) * (2 / a) ^ L :=
          mul_le_mul_of_nonneg_right h2 hpos
      _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by ring
  have h6 : Real.exp (a / 2 * t) * Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc t ^ L * Real.exp (-(a * t))
      ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * (Real.exp (a / 2 * t) * Real.exp (-(a * t))) := by ring
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by rw [h6]

/-- A polynomial in `t` against `exp (-(a t))` is bounded on `t ≥ 0`. -/
private theorem nba_poly_exp_bounded (U : ℝ) (hU : 0 ≤ U) (L N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → t ^ L * (1 + U * t) ^ N * Real.exp (-(a * t)) ≤ K := by
  refine ⟨(1 + U) ^ N * 2 ^ (N + L) * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L)), by positivity, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  have h1 : 1 + U * t ≤ (1 + U) * t := by nlinarith
  have h2 : t ^ L * (1 + U * t) ^ N ≤ (1 + U) ^ N * t ^ (N + L) := by
    calc t ^ L * (1 + U * t) ^ N ≤ t ^ L * ((1 + U) * t) ^ N := by gcongr
      _ = (1 + U) ^ N * t ^ (N + L) := by rw [mul_pow, pow_add]; ring
  have h3 := nba_pow_mul_exp_le (N + L) ha ht0
  have h4 : Real.exp (-(a / 2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h5 : (1 : ℝ) ≤ 2 ^ (N + L) := one_le_pow₀ (by norm_num)
  calc t ^ L * (1 + U * t) ^ N * Real.exp (-(a * t)) ≤
        (1 + U) ^ N * t ^ (N + L) * Real.exp (-(a * t)) := by gcongr
    _ = (1 + U) ^ N * (t ^ (N + L) * Real.exp (-(a * t))) := by ring
    _ ≤ (1 + U) ^ N * ((Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L) * 1) := by
        have h6 : 0 ≤ (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L) := by positivity
        exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 h6)) (by positivity)
    _ ≤ (1 + U) ^ N * 2 ^ (N + L) * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L)) := by
        have h6 : 0 ≤ (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L) := by positivity
        have h7 : 0 ≤ (1 + U) ^ N := by positivity
        have h8 : (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L) * 1 ≤
            2 ^ (N + L) * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L)) := by
          calc (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L) * 1 ≤
                1 * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L)) := by linarith
            _ ≤ 2 ^ (N + L) * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L)) := by gcongr
        calc (1 + U) ^ N * ((Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L) * 1) ≤
              (1 + U) ^ N * (2 ^ (N + L) * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L))) :=
            mul_le_mul_of_nonneg_left h8 h7
          _ = (1 + U) ^ N * 2 ^ (N + L) * (1 + (Nat.factorial (N + L) : ℝ) * (2 / a) ^ (N + L)) := by ring

/-- The natural cast of a predecessor is at least the predecessor. -/
private theorem nba_cast_sub_one (n : ℕ) : (n : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Nat.cast_sub h]; simp

/-- The leading-band absorption: for `t ≥ T₁`, `Λ ≥ log 16` and a cost at most `B t K (K + Λ/ω)`, the omitted-charge
factor `(6 e^{-Λ})^{⌊N_t/ω⌋ - 1}`, `N_t = ⌊ε t⌋ + 1`, pays `t^L (1 + U t)^N` and `exp (a · cost)`.
Source: `08-mixed.tex:1032–1048,1185–1190`. -/
theorem fastNeighbour_lead_arith (ε ω Kr Bc U : ℝ) (L N : ℕ) (hε : 0 < ε) (hω : 0 < ω) (hKr : 0 < Kr)
    (hBc : 0 < Bc) (hU : 0 ≤ U) :
    ∃ T₁ K₃ ac : ℝ, 1 ≤ T₁ ∧ 0 < ac ∧ 0 ≤ K₃ ∧ ∀ t Λ cost : ℝ, T₁ ≤ t → Real.log 16 ≤ Λ →
      cost ≤ Bc * t * (Kr * (Kr + Λ / ω)) →
      t ^ L * (1 + U * t) ^ N *
          (6 * Real.exp (-Λ)) ^ (⌊((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) / ω⌋₊ - 1) ≤
        K₃ * Real.exp (-(ac * cost)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl16 : 0 < Real.log 16 := by rw [hlog16]; positivity
  set c' : ℝ := ε * Real.log 16 / (32 * ω) with hc'
  have hc'0 : 0 < c' := by positivity
  obtain ⟨K, hK0, hK⟩ := nba_poly_exp_bounded U hU L N hc'0
  set ac : ℝ := min (ε / (16 * Bc * Kr)) (ε * Real.log 16 / (32 * ω * Bc * Kr ^ 2)) with hac
  have hac0 : 0 < ac := lt_min (by positivity) (by positivity)
  have hac1 : ac ≤ ε / (16 * Bc * Kr) := min_le_left _ _
  have hac2 : ac ≤ ε * Real.log 16 / (32 * ω * Bc * Kr ^ 2) := min_le_right _ _
  refine ⟨max 1 (4 * ω / ε), K, ac, le_max_left _ _, hac0, hK0, ?_⟩
  intro t Λ cost hT hΛ hcost
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hT
  have ht0 : 0 < t := by linarith
  have htω : 4 * ω / ε ≤ t := (le_max_right _ _).trans hT
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hl16 hΛ
  -- the exponent
  set s : ℕ := ⌊((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) / ω⌋₊ - 1 with hs
  have hs_lo : ε * t / (2 * ω) ≤ (s : ℝ) := by
    have h1 : ε * t < ((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) / ω - 1 < (⌊((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) / ω⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have h3 := nba_cast_sub_one ⌊((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) / ω⌋₊
    have h4 : ε * t / ω - 2 ≤ (s : ℝ) := by
      have : ε * t / ω < ((⌊ε * t⌋₊ + 1 : ℕ) : ℝ) / ω := div_lt_div_of_pos_right h1 hω
      rw [hs]; linarith
    have h5 : 2 ≤ ε * t / (2 * ω) := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hε).mp htω
      linarith
    have h6 : ε * t / ω = 2 * (ε * t / (2 * ω)) := by field_simp
    linarith
  -- the base
  have hbase : 6 * Real.exp (-Λ) ≤ Real.exp (-(Λ / 4)) := by
    have h1 : Real.exp (-(3 * Λ / 4)) ≤ 1 / 8 := by
      have h2 : -(3 * Λ / 4) ≤ -(3 * Real.log 2) := by rw [hlog16] at hΛ; linarith
      calc Real.exp (-(3 * Λ / 4)) ≤ Real.exp (-(3 * Real.log 2)) := Real.exp_le_exp.mpr h2
        _ = 1 / 8 := by
          rw [show -(3 * Real.log 2) = -Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
            Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
    have h3 : Real.exp (-Λ) = Real.exp (-(Λ / 4)) * Real.exp (-(3 * Λ / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    have := Real.exp_pos (-(Λ / 4))
    nlinarith
  have hpow : (6 * Real.exp (-Λ)) ^ s ≤ Real.exp (-(ε * t * Λ / (8 * ω))) := by
    calc (6 * Real.exp (-Λ)) ^ s ≤ Real.exp (-(Λ / 4)) ^ s := pow_le_pow_left₀ (by positivity) hbase s
      _ = Real.exp (-(Λ / 4) * s) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(ε * t * Λ / (8 * ω))) := by
          apply Real.exp_le_exp.mpr
          have : Λ / 4 * (ε * t / (2 * ω)) ≤ Λ / 4 * s := by gcongr
          have h7 : Λ / 4 * (ε * t / (2 * ω)) = ε * t * Λ / (8 * ω) := by field_simp; ring
          linarith
  -- the cost
  have hcostle : ac * cost ≤ ε * t * Λ / (16 * ω) + ε * Real.log 16 / (32 * ω) * t := by
    have h1 : ac * cost ≤ ac * (Bc * t * (Kr * (Kr + Λ / ω))) := mul_le_mul_of_nonneg_left hcost hac0.le
    have h2 : ac * (Bc * t * (Kr * (Kr + Λ / ω))) =
        (ac * (Bc * Kr)) * (t * Λ / ω) + (ac * (Bc * Kr ^ 2)) * t := by ring
    have h3 : ac * (Bc * Kr) ≤ ε / 16 := by
      calc ac * (Bc * Kr) ≤ ε / (16 * Bc * Kr) * (Bc * Kr) := by gcongr
        _ = ε / 16 := by field_simp
    have h4 : ac * (Bc * Kr ^ 2) ≤ ε * Real.log 16 / (32 * ω) := by
      calc ac * (Bc * Kr ^ 2) ≤ ε * Real.log 16 / (32 * ω * Bc * Kr ^ 2) * (Bc * Kr ^ 2) := by gcongr
        _ = ε * Real.log 16 / (32 * ω) := by field_simp
    have h5 : 0 ≤ t * Λ / ω := by positivity
    have h6 : (ac * (Bc * Kr)) * (t * Λ / ω) ≤ ε / 16 * (t * Λ / ω) := by gcongr
    have h7 : (ac * (Bc * Kr ^ 2)) * t ≤ ε * Real.log 16 / (32 * ω) * t := by gcongr
    have h8 : ε / 16 * (t * Λ / ω) = ε * t * Λ / (16 * ω) := by field_simp
    linarith
  have hexp : Real.exp (-(ε * t * Λ / (8 * ω))) ≤ Real.exp (-(c' * t)) * Real.exp (-(ac * cost)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ε * Real.log 16 * t / (16 * ω) ≤ ε * t * Λ / (16 * ω) := by
      have : ε * Real.log 16 * t ≤ ε * t * Λ := by
        calc ε * Real.log 16 * t = (ε * t) * Real.log 16 := by ring
          _ ≤ (ε * t) * Λ := by gcongr
          _ = ε * t * Λ := by ring
      exact div_le_div_of_nonneg_right this (by positivity)
    have h2 : c' * t = ε * Real.log 16 / (32 * ω) * t := by rw [hc']
    have h3 : ε * t * Λ / (8 * ω) = 2 * (ε * t * Λ / (16 * ω)) := by field_simp; ring
    have h4 : ε * Real.log 16 / (32 * ω) * t = (ε * Real.log 16 * t / (16 * ω)) / 2 := by field_simp; ring
    linarith
  have hKt := hK t ht1
  calc t ^ L * (1 + U * t) ^ N * (6 * Real.exp (-Λ)) ^ s ≤
        t ^ L * (1 + U * t) ^ N * (Real.exp (-(c' * t)) * Real.exp (-(ac * cost))) := by
        gcongr
        exact hpow.trans hexp
    _ = (t ^ L * (1 + U * t) ^ N * Real.exp (-(c' * t))) * Real.exp (-(ac * cost)) := by ring
    _ ≤ K * Real.exp (-(ac * cost)) := by gcongr

/-- The ratio-band absorption: for `t ≥ 1` and `z ≤ 4 t`, `t^L 2^{-⌊γ t⌋}` pays `exp (a z)`.
Source: `08-mixed.tex:1166–1183,1197–1210`. -/
theorem fastNeighbour_ratio_arith (γ : ℝ) (L : ℕ) (hγ : 0 < γ) :
    ∃ K₃ ac : ℝ, 0 < ac ∧ 0 ≤ K₃ ∧ ∀ t z : ℝ, 1 ≤ t → z ≤ 4 * t →
      t ^ L * (1 / 2) ^ (⌊γ * t⌋₊) ≤ K₃ * Real.exp (-(ac * z)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log 2 * γ with ha
  have ha0 : 0 < a := by positivity
  refine ⟨2 * ((Nat.factorial L : ℝ) * (2 / a) ^ L), a / 8, by positivity, by positivity, ?_⟩
  intro t z ht hz
  have ht0 : 0 ≤ t := by linarith
  have h1 : ((1 : ℝ) / 2) ^ (⌊γ * t⌋₊) ≤ 2 * Real.exp (-(a * t)) := by
    have hfl : γ * t - 1 < (⌊γ * t⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : ((1 : ℝ) / 2) ^ (⌊γ * t⌋₊) = Real.exp (-(Real.log 2 * (⌊γ * t⌋₊ : ℝ))) := by
      rw [show -(Real.log 2 * (⌊γ * t⌋₊ : ℝ)) = (⌊γ * t⌋₊ : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [h2]
    have h3 : Real.exp (-(Real.log 2 * (⌊γ * t⌋₊ : ℝ))) ≤ Real.exp (Real.log 2 - a * t) := by
      apply Real.exp_le_exp.mpr
      rw [ha]; nlinarith
    calc Real.exp (-(Real.log 2 * (⌊γ * t⌋₊ : ℝ))) ≤ Real.exp (Real.log 2 - a * t) := h3
      _ = 2 * Real.exp (-(a * t)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
  have h4 := nba_pow_mul_exp_le L ha0 ht0
  have h5 : Real.exp (-(a / 2 * t)) ≤ Real.exp (-(a / 8 * z)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc t ^ L * (1 / 2) ^ (⌊γ * t⌋₊) ≤ t ^ L * (2 * Real.exp (-(a * t))) := by gcongr
    _ = 2 * (t ^ L * Real.exp (-(a * t))) := by ring
    _ ≤ 2 * ((Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t))) := by gcongr
    _ ≤ 2 * ((Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 8 * z))) := by gcongr
    _ = 2 * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * Real.exp (-(a / 8 * z)) := by ring

end Hilbert16.MixedLayers
