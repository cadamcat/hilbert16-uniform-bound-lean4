import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Slice
/-! # The side barrier is at least one while the own cosine is at least `ε/(2Λ)` -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

/-- A quantitative form of `Hilbert16.FlagContours.barrier_re_pos`: in the regime, while the own
cosine is at least `ε/(2Λ_j)`, the real part of the side barrier is at least one.

Proof sketch. As in the proof of `barrier_re_pos` (FlagContours/Band.lean:307–345): with
`X := exp (f_j u) * cos θ`, it shows `X * (49/50) ≤ Re Z_j` (`hown`), the later terms are at most
`X/50` (`hlater`, `later_term_small`) and the margin is at most `X/50` (`margin_re_small`), so
`Re barrier ≥ (47/50) X`. It remains `(47/50) X ≥ 1`: `cos θ ≥ ε/(2Λ_j) ≥ 1000 / f_j²` (the bound
`Λ_j ≤ ε f_j² / 2000` is the step `hΛf` inside `margin_re_small`, from `(hR.big j).2.1`, `hε` and
`hR.rate_upper`), so `X ≥ 1000 exp f_j / f_j² ≥ 500` since `f_j ≥ 100` (`hR.f_ge j`) and `f² / 2 ≤ exp f` for
`f ≥ 0` (`Real.pow_div_factorial_le_exp` with `n = 2`). -/
theorem barrier_re_ge_one (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hεm : 0 < εmin) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    1 ≤ ((D σ j).barrier j w K (atHeight σ u s)).re := by
  rw [barrier_re]
  have hΛ0 := hR.rate_pos' j
  have hε0 : 0 < ε := by linarith
  have hc0 : 0 < Real.cos (th (D σ j) σ j u s) :=
    lt_of_lt_of_le (div_pos hε0 (by linarith)) hcos
  have hf : 100 ≤ P.referenceLog j u := hR.f_ge j
  have hf0 : 0 < P.referenceLog j u := by linarith
  have hfne : P.referenceLog j u ≠ 0 := hf0.ne'
  have hεne : ε ≠ 0 := hε0.ne'
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  have hm0 : (0 : ℝ) < m := by linarith
  have hmne : (m : ℝ) ≠ 0 := hm0.ne'
  have hQ := (hR.big j).2.1
  have hΛ := hR.rate_upper hC hP j
  have hpl := one_le_plg (Pw := Pw) (show (1 : ℝ) ≤ P.referenceLog j u by linarith)
  -- `Λ_j ≤ ε f² / 2000`, as in the proof of `margin_re_small`
  have hΛf : P.rate j u ≤ ε * P.referenceLog j u ^ 2 / 2000 := by
    have h1 : C * plg Pw (P.referenceLog j u) ≤ ε * P.referenceLog j u / 2000 := by
      have h0 : 1000 * (m : ℝ) * w * (C * plg Pw (P.referenceLog j u))
          ≤ εmin * P.referenceLog j u := by linarith
      have h2 : 2000 * (C * plg Pw (P.referenceLog j u))
          ≤ 1000 * (m : ℝ) * w * (C * plg Pw (P.referenceLog j u)) := by
        have hCp : 0 ≤ C * plg Pw (P.referenceLog j u) := by nlinarith [H.constant_positive]
        have : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
        nlinarith
      nlinarith
    calc P.rate j u ≤ C * P.referenceLog j u * plg Pw (P.referenceLog j u) := hΛ
      _ = P.referenceLog j u * (C * plg Pw (P.referenceLog j u)) := by ring
      _ ≤ P.referenceLog j u * (ε * P.referenceLog j u / 2000) :=
          mul_le_mul_of_nonneg_left h1 hf0.le
      _ = ε * P.referenceLog j u ^ 2 / 2000 := by ring
  -- the own cosine is at least `1000 / f²`
  have hc : 1000 / P.referenceLog j u ^ 2 ≤ Real.cos (th (D σ j) σ j u s) := by
    calc 1000 / P.referenceLog j u ^ 2
        = ε / (2 * (ε * P.referenceLog j u ^ 2 / 2000)) := by
          field_simp
          ring
      _ ≤ ε / (2 * P.rate j u) :=
          div_le_div_of_nonneg_left hε0.le (by linarith) (by linarith)
      _ ≤ Real.cos (th (D σ j) σ j u s) := hcos
  -- `exp f ≥ f² / 2`, so the product `X = exp f * cos θ` is at least `500`
  have hq : P.referenceLog j u ^ 2 / 2 ≤ Real.exp (P.referenceLog j u) := by
    linarith [Real.quadratic_le_exp_of_nonneg hf0.le]
  have hX500' : 500 ≤ Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) := by
    have hA : Real.exp (P.referenceLog j u) * (1000 / P.referenceLog j u ^ 2) ≤
        Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    have hB : P.referenceLog j u ^ 2 / 2 * (1000 / P.referenceLog j u ^ 2) ≤
        Real.exp (P.referenceLog j u) * (1000 / P.referenceLog j u ^ 2) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have hD : P.referenceLog j u ^ 2 / 2 * (1000 / P.referenceLog j u ^ 2) = 500 := by
      field_simp
      ring
    linarith
  set X := Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) with hX
  have hX500 : 500 ≤ X := hX500'
  have hX0 : 0 < X := by linarith
  -- the own term
  have hown : X * (49 / 50) ≤ ((D σ j).scale j (atHeight σ u s)).re := by
    rw [scale_re_eq, hX]
    have hρ1 := (rl_bounds hR hw σ (le_refl j) hs).1
    have h1 : Real.exp (P.referenceLog j u) * (49 / 50)
        ≤ Real.exp (rl (D σ j) σ j u s) := by
      calc Real.exp (P.referenceLog j u) * (49 / 50)
          ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
            mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
        _ = Real.exp (P.referenceLog j u - H.error.value u) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hρ1
    have h2 := mul_le_mul_of_nonneg_right h1 hc0.le
    calc Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) * (49 / 50)
        = Real.exp (P.referenceLog j u) * (49 / 50) * Real.cos (th (D σ j) σ j u s) := by ring
      _ ≤ _ := h2
  -- the later terms
  have hlater : w * ∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re ≤
      X / 50 := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (j < ·), w * ((D σ j).scale i (atHeight σ u s)).re
        ≤ ∑ _i ∈ Finset.univ.filter (j < ·), X / (50 * m) := by
          apply Finset.sum_le_sum
          intro i hi
          exact later_term_small hR hC hP hw (by linarith) hε hε2 hεm σ
            (Finset.mem_filter.1 hi).2 hs hcos
      _ = ((Finset.univ.filter (j < ·)).card : ℝ) * (X / (50 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (X / (50 * m)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ = X / 50 := by field_simp
  -- the margin
  have hmar : (margin (D σ j) j K (atHeight σ u s)).re ≤ X / 50 :=
    margin_re_small hR hC hP hw hwt hε hεm σ j hK2 hs hcos
  rw [margin] at hmar
  linarith

end Hilbert16.OneRateLayers.PathSupply
