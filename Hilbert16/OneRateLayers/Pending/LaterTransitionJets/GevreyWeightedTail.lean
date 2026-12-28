import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
/-!
# Tails of a weighted Gevrey series

Beyond the degree `D`, a Gevrey-1 series `∑ (1 + d)^N G^{d+1} d! (2/Λ)^d w_d` with step weights
is at most a constant times `(2/Λ)^{D+1}`, uniformly in `Λ ≥ η`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- Factorial of a shifted index: `(e + m)! ≤ (e + m + 1)^m · e!`. -/
private lemma factorial_add_le_pow_mul_factorial (e m : ℕ) :
    (e + m).factorial ≤ (e + m + 1) ^ m * e.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : e + (m + 1) = (e + m) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    calc (e + m + 1) * (e + m).factorial ≤ (e + m + 1) * ((e + m + 1) ^ m * e.factorial) :=
          Nat.mul_le_mul le_rfl ih
      _ = (e + m + 1) ^ (m + 1) * e.factorial := by ring
      _ ≤ (e + m + 1 + 1) ^ (m + 1) * e.factorial :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) le_rfl

/-- Term bound for a tail at `d = e + D + 1`: the summand at `d` is at most
`(D + 2)^(N + D + 1) G^(D + 1) (2/Λ)^(D + 1)` times the summand of the shifted series at `e`. -/
private lemma weighted_tail_term_le (G Λ w : ℝ) (N D e d : ℕ) (hG : 0 < G) (hΛ : 0 < Λ)
    (hw : 0 ≤ w) (hd : d = e + D + 1) :
    (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w ≤
      ((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * (2 / Λ) ^ (D + 1) *
        ((1 + (e : ℝ)) ^ (N + D + 1) * G ^ (e + 1) * (e.factorial : ℝ) * (2 / Λ) ^ e * w) := by
  subst hd
  have hA0 : (0 : ℝ) ≤ 1 + ((e + D + 1 : ℕ) : ℝ) := by positivity
  have hdD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hle : 1 + ((e + D + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 2) * (1 + (e : ℝ)) := by
    push_cast
    nlinarith [mul_nonneg hdD he0]
  have hfac : ((e + D + 1).factorial : ℝ) ≤
      (1 + ((e + D + 1 : ℕ) : ℝ)) ^ (D + 1) * (e.factorial : ℝ) := by
    have h := factorial_add_le_pow_mul_factorial e (D + 1)
    have h1 : e + (D + 1) = e + D + 1 := by omega
    rw [h1] at h
    have h2 : ((e + D + 1).factorial : ℝ) ≤
        ((e + D + 1 + 1 : ℕ) : ℝ) ^ (D + 1) * (e.factorial : ℝ) := by
      exact_mod_cast h
    have h3 : ((e + D + 1 + 1 : ℕ) : ℝ) = 1 + ((e + D + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h3] at h2
    exact h2
  have hX : (1 + ((e + D + 1 : ℕ) : ℝ)) ^ N * ((e + D + 1).factorial : ℝ) ≤
      ((D : ℝ) + 2) ^ (N + D + 1) * (1 + (e : ℝ)) ^ (N + D + 1) * (e.factorial : ℝ) := by
    calc (1 + ((e + D + 1 : ℕ) : ℝ)) ^ N * ((e + D + 1).factorial : ℝ)
        ≤ (1 + ((e + D + 1 : ℕ) : ℝ)) ^ N *
            ((1 + ((e + D + 1 : ℕ) : ℝ)) ^ (D + 1) * (e.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg hA0 N)
      _ = (1 + ((e + D + 1 : ℕ) : ℝ)) ^ (N + D + 1) * (e.factorial : ℝ) := by ring
      _ ≤ (((D : ℝ) + 2) * (1 + (e : ℝ))) ^ (N + D + 1) * (e.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hle _) (Nat.cast_nonneg _)
      _ = ((D : ℝ) + 2) ^ (N + D + 1) * (1 + (e : ℝ)) ^ (N + D + 1) * (e.factorial : ℝ) := by
          rw [mul_pow]
  have hiΛ : (0 : ℝ) ≤ 2 / Λ := div_nonneg (by norm_num) hΛ.le
  have hK : 0 ≤ G ^ (D + 1) * (2 / Λ) ^ (D + 1) :=
    mul_nonneg (pow_nonneg hG.le _) (pow_nonneg hiΛ _)
  have hM : 0 ≤ G ^ (e + 1) * (2 / Λ) ^ e * w :=
    mul_nonneg (mul_nonneg (pow_nonneg hG.le _) (pow_nonneg hiΛ _)) hw
  calc (1 + ((e + D + 1 : ℕ) : ℝ)) ^ N * G ^ (e + D + 1 + 1) * ((e + D + 1).factorial : ℝ) *
        (2 / Λ) ^ (e + D + 1) * w
      = ((1 + ((e + D + 1 : ℕ) : ℝ)) ^ N * ((e + D + 1).factorial : ℝ)) *
          (G ^ (D + 1) * (2 / Λ) ^ (D + 1)) * (G ^ (e + 1) * (2 / Λ) ^ e * w) := by ring
    _ ≤ (((D : ℝ) + 2) ^ (N + D + 1) * (1 + (e : ℝ)) ^ (N + D + 1) * (e.factorial : ℝ)) *
          (G ^ (D + 1) * (2 / Λ) ^ (D + 1)) * (G ^ (e + 1) * (2 / Λ) ^ e * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hK) hM
    _ = ((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * (2 / Λ) ^ (D + 1) *
          ((1 + (e : ℝ)) ^ (N + D + 1) * G ^ (e + 1) * (e.factorial : ℝ) * (2 / Λ) ^ e * w) := by
        ring

/-- A function vanishing below `k` is summable exactly when its shift by `k` is, and then its
sum equals the sum of the shifted function. -/
private lemma summable_and_tsum_of_shift (F : ℕ → ℝ) (k : ℕ) (hz : ∀ d, d < k → F d = 0)
    (hs : Summable (fun e : ℕ => F (e + k))) :
    Summable F ∧ ∑' d, F d = ∑' e, F (e + k) := by
  have hF : Summable F := (summable_nat_add_iff k).mp hs
  have h0 : ∑ i ∈ Finset.range k, F i = 0 :=
    Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_range.mp hi))
  refine ⟨hF, ?_⟩
  rw [← hF.sum_add_tsum_nat_add k, h0, zero_add]

/-- **Weighted Gevrey tail.** Under the hypotheses of `gevrey_weighted_sum_bound`, the terms of
degree `d > D` sum to at most `S (2/Λ)^{D+1}` with `S` depending only on `G, p, η, N, D`.

Proof sketch. Write `d = e + D + 1` (`tsum_eq_zero_add`-type reindexing, or
`sum_add_tsum_nat_add` with the terms `d ≤ D` equal to zero). Then `d! ≤ (1 + d)^{D+1} e!`,
`(2/Λ)^d = (2/Λ)^{D+1} (2/Λ)^e`, `G^{d+1} = G^{D+1} G^{e+1}` and `(1 + d) ≤ (D + 2) (1 + e)`, so the
term is at most `(D + 2)^{N+D+1} G^{D+1} (2/Λ)^{D+1}` times `(1 + e)^{N+D+1} G^{e+1} e! (2/Λ)^e w'_e` with
the shifted weights `w'_e := w (e + D + 1)`. These satisfy the hypotheses of
`gevrey_weighted_sum_bound` at `a' := a - (D + 1) ≤ a ≤ (9/8) p Λ` (`a - d = a' - e`), which gives the
summability and the bound `S'` for the exponent `N + D + 1`; take
`S := (D + 2)^{N+D+1} G^{D+1} S'` (and `max S 0`). Source: `07-regular.tex:478–509`
(`|∑_{a=J}^{N_opt} F_a h₀^a| ≤ C_J |h₀|^J`). -/
theorem gevrey_weighted_tail_bound (G p η : ℝ) (N D : ℕ) (hG : 0 < G) (hp : 0 < p)
    (hpG : 8 * p * G ≤ 1) (hη : 0 < η) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (Λ a : ℝ) (w : ℕ → ℝ), η ≤ Λ → a ≤ 9 / 8 * p * Λ →
      (∀ d, 0 ≤ w d ∧ w d ≤ 2) → (∀ d : ℕ, a ≤ d → w d ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) →
      Summable (fun d : ℕ => if D < d then (1 + d : ℝ) ^ N * G ^ (d + 1) * (d.factorial : ℝ) *
        (2 / Λ) ^ d * w d else 0) ∧
      ∑' d : ℕ, (if D < d then (1 + d : ℝ) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d
        else 0) ≤ S * (2 / Λ) ^ (D + 1) := by
  obtain ⟨S', hS'⟩ := gevrey_weighted_sum_bound G p η (N + D + 1) hG hp hpG hη
  refine ⟨((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * max S' 0, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hG.le _))
      (le_max_right _ _)
  intro Λ a w hηΛ ha hwb hwa
  have hΛ : 0 < Λ := lt_of_lt_of_le hη hηΛ
  have hx : 0 ≤ 2 / Λ := div_nonneg (by norm_num) hΛ.le
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have ha' : a - ((D : ℝ) + 1) ≤ 9 / 8 * p * Λ := by linarith
  have hwa' : ∀ e : ℕ, a - ((D : ℝ) + 1) ≤ (e : ℝ) →
      w (e + (D + 1)) ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (a - ((D : ℝ) + 1) - (e : ℝ))) := by
    intro e he
    have hdle : a ≤ ((e + (D + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have h := hwa (e + (D + 1)) hdle
    have hsub : a - ((e + (D + 1) : ℕ) : ℝ) = a - ((D : ℝ) + 1) - (e : ℝ) := by
      push_cast
      ring
    rw [hsub] at h
    exact h
  obtain ⟨hsum', htsum'⟩ := hS' Λ (a - ((D : ℝ) + 1)) (fun e => w (e + (D + 1)))
    hηΛ ha' (fun e => hwb (e + (D + 1))) hwa'
  have hF0 : ∀ d : ℕ, 0 ≤ (if D < d then (1 + (d : ℝ)) ^ N * G ^ (d + 1) *
      (d.factorial : ℝ) * (2 / Λ) ^ d * w d else 0) := by
    intro d
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (pow_nonneg hG.le _)) (Nat.cast_nonneg _)) (pow_nonneg hx _)) (hwb d).1
    · exact le_rfl
  have hz : ∀ d, d < D + 1 → (if D < d then (1 + (d : ℝ)) ^ N * G ^ (d + 1) *
      (d.factorial : ℝ) * (2 / Λ) ^ d * w d else 0) = 0 := by
    intro d hd
    have hnot : ¬ D < d := by omega
    simp [hnot]
  have hterm : ∀ e : ℕ, (if D < e + (D + 1) then (1 + ((e + (D + 1) : ℕ) : ℝ)) ^ N *
      G ^ (e + (D + 1) + 1) * ((e + (D + 1)).factorial : ℝ) * (2 / Λ) ^ (e + (D + 1)) *
      w (e + (D + 1)) else 0) ≤ ((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * (2 / Λ) ^ (D + 1) *
      ((1 + (e : ℝ)) ^ (N + D + 1) * G ^ (e + 1) * (e.factorial : ℝ) * (2 / Λ) ^ e *
        w (e + (D + 1))) := by
    intro e
    have hlt : D < e + (D + 1) := by omega
    simp only [hlt, ↓reduceIte]
    exact weighted_tail_term_le G Λ (w (e + (D + 1))) N D e (e + (D + 1)) hG hΛ
      (hwb (e + (D + 1))).1 (by omega)
  have hsF : Summable (fun e : ℕ => if D < e + (D + 1) then (1 + ((e + (D + 1) : ℕ) : ℝ)) ^ N *
      G ^ (e + (D + 1) + 1) * ((e + (D + 1)).factorial : ℝ) * (2 / Λ) ^ (e + (D + 1)) *
      w (e + (D + 1)) else 0) :=
    Summable.of_nonneg_of_le (fun e => hF0 (e + (D + 1))) hterm
      (hsum'.mul_left (((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * (2 / Λ) ^ (D + 1)))
  have hC0 : 0 ≤ ((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * (2 / Λ) ^ (D + 1) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hG.le _)) (pow_nonneg hx _)
  obtain ⟨hFs, hFt⟩ := summable_and_tsum_of_shift
    (fun d : ℕ => if D < d then (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) *
      (2 / Λ) ^ d * w d else 0) (D + 1) hz hsF
  refine ⟨hFs, hFt.le.trans ?_⟩
  refine (Summable.tsum_le_tsum hterm hsF
    (hsum'.mul_left (((D : ℝ) + 2) ^ (N + D + 1) * G ^ (D + 1) * (2 / Λ) ^ (D + 1)))).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left htsum' hC0).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_max_left S' 0) hC0).trans (le_of_eq ?_)
  ring

end Hilbert16.OneRateLayers
