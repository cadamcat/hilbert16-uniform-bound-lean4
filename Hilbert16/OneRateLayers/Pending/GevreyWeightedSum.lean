import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Gevrey series truncated by a doubly exponential step
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Filter

private lemma gevrey_factorial_mul_pow_le (d : ℕ) {x c : ℝ} (hx : 0 ≤ x) (hdx : (d : ℝ) * x ≤ c) :
    (d.factorial : ℝ) * x ^ d ≤ c ^ d := by
  have hd : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  calc (d.factorial : ℝ) * x ^ d ≤ (d : ℝ) ^ d * x ^ d :=
        mul_le_mul_of_nonneg_right hd (pow_nonneg hx d)
    _ = ((d : ℝ) * x) ^ d := (mul_pow _ _ _).symm
    _ ≤ c ^ d := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hx) hdx d

private lemma gevrey_term_le_region_one (G p Λ : ℝ) (N d : ℕ) (w : ℝ) (hG : 0 < G) (hp : 0 < p)
    (hpG : 8 * p * G ≤ 1) (hΛ : 0 < Λ) (hd : (d : ℝ) ≤ 2 * p * Λ) (hw0 : 0 ≤ w) (hw : w ≤ 2) :
    (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w
      ≤ 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d := by
  have hx : (0 : ℝ) ≤ 2 / Λ := div_nonneg (by norm_num) hΛ.le
  have hdx : (d : ℝ) * (2 / Λ) ≤ 4 * p := by
    have h1 : (d : ℝ) * (2 / Λ) = 2 * d / Λ := by ring
    rw [h1, div_le_iff₀ hΛ]
    linarith
  have h1 : (d.factorial : ℝ) * (2 / Λ) ^ d ≤ (4 * p) ^ d :=
    gevrey_factorial_mul_pow_le d hx hdx
  have h2 : (4 * p * G) ^ d ≤ (1 / 2 : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have hGd : 0 ≤ G ^ d := pow_nonneg hG.le d
  have key : G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d ≤ G * (1 / 2 : ℝ) ^ d := by
    calc G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d
        = G * (G ^ d * ((d.factorial : ℝ) * (2 / Λ) ^ d)) := by ring
      _ ≤ G * (G ^ d * (4 * p) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hGd) hG.le
      _ = G * (4 * p * G) ^ d := by ring
      _ ≤ G * (1 / 2 : ℝ) ^ d := mul_le_mul_of_nonneg_left h2 hG.le
  have hN : 0 ≤ (1 + (d : ℝ)) ^ N := pow_nonneg (by positivity) N
  calc (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w
      = (1 + (d : ℝ)) ^ N * (G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d) * w := by ring
    _ ≤ (1 + (d : ℝ)) ^ N * (G * (1 / 2 : ℝ) ^ d) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left key hN) hw hw0
          (mul_nonneg hN (mul_nonneg hG.le (pow_nonneg (by norm_num) d)))
    _ = 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d := by ring

private lemma gevrey_term_le_region_two (G p η Λ a : ℝ) (N d : ℕ) (w : ℝ) (hG : 0 < G) (hp : 0 < p)
    (hη : 0 < η) (hηΛ : η ≤ Λ) (ha : a ≤ 9 / 8 * p * Λ) (hd : 2 * p * Λ < (d : ℝ)) (hw0 : 0 ≤ w)
    (hw : w ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) :
    (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w
      ≤ 2 * G * (1 + (d : ℝ)) ^ N * (2 * G / η) ^ d * (d.factorial : ℝ)
          * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le hη hηΛ
  have hpΛ : 0 < p * Λ := mul_pos hp hΛ
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdiff : 7 / 16 * (d : ℝ) ≤ (d : ℝ) - a := by linarith
  have hsinh : Real.sinh (a - d) ≤ (1 - Real.exp (7 / 16 * (d : ℝ))) / 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (a - d) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : Real.exp (7 / 16 * (d : ℝ)) ≤ Real.exp (-(a - d)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  have hz1 : 1 ≤ Real.exp (7 / 16 * (d : ℝ)) := by
    have := Real.add_one_le_exp (7 / 16 * (d : ℝ))
    linarith
  have hs0 : Real.sinh (a - d) ≤ 0 := by linarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hexp : Real.sqrt 2 * Real.sinh (a - d) ≤ -((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hsqrt1) (neg_nonneg.2 hs0)]
  have hwE : w ≤ 2 * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)) :=
    hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by norm_num))
  have hK : 2 / Λ ≤ 2 / η := by
    rw [div_le_div_iff₀ hΛ hη]
    linarith
  have hpow : (2 / Λ) ^ d ≤ (2 / η) ^ d :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) hΛ.le) hK d
  have hcnn : 0 ≤ (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by positivity) N) (pow_nonneg hG.le _)) (Nat.cast_nonneg _)
  calc (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w
      = ((1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ)) * ((2 / Λ) ^ d * w) := by ring
    _ ≤ ((1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ))
          * ((2 / η) ^ d * (2 * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow hwE hw0 (pow_nonneg (div_nonneg (by norm_num) hη.le) d)) hcnn
    _ = 2 * G * (1 + (d : ℝ)) ^ N * (2 * G / η) ^ d * (d.factorial : ℝ)
          * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)) := by
        rw [show 2 * G / η = G * (2 / η) by ring, mul_pow]
        ring

private lemma gevrey_summable_A (G : ℝ) (N : ℕ) (hG : 0 ≤ G) :
    Summable (fun d : ℕ => 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d) := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hg : Summable (fun d : ℕ => (2 * G * 2 ^ N) * ((d : ℝ) ^ N * (1 / 2 : ℝ) ^ d)) :=
    (summable_pow_mul_geometric_of_norm_lt_one N hr).mul_left (2 * G * 2 ^ N)
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (1 + (d : ℝ)) ^ N ≤ (2 * (d : ℝ)) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  have hnn : 0 ≤ 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hG) (pow_nonneg (by positivity) N))
      (pow_nonneg (by norm_num) d)
  rw [Real.norm_of_nonneg hnn]
  calc 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d
      ≤ 2 * G * (2 * (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two hG))
          (pow_nonneg (by norm_num) d)
    _ = (2 * G * 2 ^ N) * ((d : ℝ) ^ N * (1 / 2 : ℝ) ^ d) := by
        rw [mul_pow]; ring

private lemma gevrey_exp_half_bound (d : ℕ) (z : ℝ) (hz : 2 ≤ z) :
    z ^ d * Real.exp (-((z - 1) / 2)) ≤ 4 ^ d * (d.factorial : ℝ) := by
  have hy0 : 0 ≤ (z - 1) / 2 := by linarith
  have hyz : z / 4 ≤ (z - 1) / 2 := by linarith
  have hz4 : 0 ≤ z / 4 := by linarith
  have h1 : (z / 4) ^ d ≤ ((z - 1) / 2) ^ d := pow_le_pow_left₀ hz4 hyz d
  have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h2 : ((z - 1) / 2) ^ d / (d.factorial : ℝ) ≤ Real.exp ((z - 1) / 2) :=
    Real.pow_div_factorial_le_exp _ hy0 d
  have h3 : ((z - 1) / 2) ^ d ≤ Real.exp ((z - 1) / 2) * (d.factorial : ℝ) :=
    (div_le_iff₀ hf).1 h2
  have hE : Real.exp (-((z - 1) / 2)) * Real.exp ((z - 1) / 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hEnn : 0 ≤ Real.exp (-((z - 1) / 2)) := (Real.exp_pos _).le
  have h5 : (z / 4) ^ d * Real.exp (-((z - 1) / 2)) ≤ (d.factorial : ℝ) := by
    calc (z / 4) ^ d * Real.exp (-((z - 1) / 2))
        ≤ (Real.exp ((z - 1) / 2) * (d.factorial : ℝ)) * Real.exp (-((z - 1) / 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h3) hEnn
      _ = (d.factorial : ℝ) * (Real.exp (-((z - 1) / 2)) * Real.exp ((z - 1) / 2)) := by ring
      _ = (d.factorial : ℝ) := by rw [hE, mul_one]
  have h7 : (4 : ℝ) ^ d * (z / 4) ^ d = z ^ d := by
    rw [← mul_pow]
    congr 1
    ring
  calc z ^ d * Real.exp (-((z - 1) / 2))
      = ((4 : ℝ) ^ d * (z / 4) ^ d) * Real.exp (-((z - 1) / 2)) := by rw [h7]
    _ = (4 : ℝ) ^ d * ((z / 4) ^ d * Real.exp (-((z - 1) / 2))) := by ring
    _ ≤ (4 : ℝ) ^ d * (d.factorial : ℝ) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 4 ^ d * (d.factorial : ℝ) := rfl

private lemma gevrey_comb (N d : ℕ) :
    (1 + (d : ℝ)) ^ N * ((1 / 2 : ℝ) ^ (N + 2)) ^ d ≤ (1 / 4 : ℝ) ^ d := by
  have h2d' : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self (n := d)
  have h2d : (d : ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast h2d'
  have hp1 : (1 + (d : ℝ)) ^ N ≤ ((2 : ℝ) ^ d) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  have hc4 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (N + 2) = 1 / 4 := by
    rw [one_div_pow, pow_add]
    field_simp
    norm_num
  calc (1 + (d : ℝ)) ^ N * ((1 / 2 : ℝ) ^ (N + 2)) ^ d
      ≤ ((2 : ℝ) ^ d) ^ N * ((1 / 2 : ℝ) ^ (N + 2)) ^ d :=
        mul_le_mul_of_nonneg_right hp1 (pow_nonneg (by positivity) d)
    _ = ((2 : ℝ) ^ N) ^ d * ((1 / 2 : ℝ) ^ (N + 2)) ^ d := by rw [pow_right_comm]
    _ = ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (N + 2)) ^ d := (mul_pow _ _ _).symm
    _ = (1 / 4 : ℝ) ^ d := by rw [hc4]

private lemma gevrey_B_abstract (G K c z E : ℝ) (N d : ℕ) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hz : 2 ≤ z) (hEz : z ^ d * E ≤ 4 ^ d * (d.factorial : ℝ))
    (hcz : 4 * K * ((d : ℝ) * d) ≤ c * z) (hcomb : (1 + (d : ℝ)) ^ N * c ^ d ≤ (1 / 4 : ℝ) ^ d) :
    2 * G * (1 + (d : ℝ)) ^ N * K ^ d * (d.factorial : ℝ) * E ≤ 2 * G * (1 / 4 : ℝ) ^ d := by
  have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hzd : 0 < z ^ d := pow_pos (by linarith) d
  have hfac : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hfacpos : (0 : ℝ) ≤ (d.factorial : ℝ) := Nat.cast_nonneg _
  have h4K : 0 ≤ 4 * K := by linarith
  have hKE : K ^ d * (d.factorial : ℝ) * (z ^ d * E) ≤ c ^ d * z ^ d := by
    calc K ^ d * (d.factorial : ℝ) * (z ^ d * E)
        ≤ K ^ d * (d.factorial : ℝ) * (4 ^ d * (d.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hEz (mul_nonneg (pow_nonneg hK d) hfacpos)
      _ = (4 * K) ^ d * ((d.factorial : ℝ) * (d.factorial : ℝ)) := by ring
      _ ≤ (4 * K) ^ d * ((d : ℝ) ^ d * (d : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hfac hfac hfacpos (pow_nonneg hdnn d))
            (pow_nonneg h4K d)
      _ = (4 * K * ((d : ℝ) * d)) ^ d := by ring
      _ ≤ (c * z) ^ d :=
          pow_le_pow_left₀ (mul_nonneg h4K (mul_nonneg hdnn hdnn)) hcz d
      _ = c ^ d * z ^ d := mul_pow c z d
  have hfinal : K ^ d * (d.factorial : ℝ) * E ≤ c ^ d := by
    have e : K ^ d * (d.factorial : ℝ) * (z ^ d * E) = (K ^ d * (d.factorial : ℝ) * E) * z ^ d := by
      ring
    rw [e] at hKE
    exact le_of_mul_le_mul_right hKE hzd
  calc 2 * G * (1 + (d : ℝ)) ^ N * K ^ d * (d.factorial : ℝ) * E
      = (2 * G * (1 + (d : ℝ)) ^ N) * (K ^ d * (d.factorial : ℝ) * E) := by ring
    _ ≤ (2 * G * (1 + (d : ℝ)) ^ N) * c ^ d :=
        mul_le_mul_of_nonneg_left hfinal (mul_nonneg (mul_nonneg zero_le_two hG)
          (pow_nonneg (by positivity) N))
    _ = 2 * G * ((1 + (d : ℝ)) ^ N * c ^ d) := by ring
    _ ≤ 2 * G * (1 / 4 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hcomb (mul_nonneg zero_le_two hG)

private lemma gevrey_B_term_le (G K : ℝ) (N d : ℕ) (hG : 0 ≤ G) (hK : 0 ≤ K) (hd : (3 : ℝ) ≤ d)
    (hdc : 4 * K * (6 * (16 / 7 : ℝ) ^ 3) ≤ (d : ℝ) * (1 / 2 : ℝ) ^ (N + 2)) :
    2 * G * (1 + (d : ℝ)) ^ N * K ^ d * (d.factorial : ℝ)
        * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2))
      ≤ 2 * G * (1 / 4 : ℝ) ^ d := by
  have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 2) := by positivity
  have hz2 : 2 ≤ Real.exp (7 / 16 * (d : ℝ)) := by
    have := Real.add_one_le_exp (7 / 16 * (d : ℝ))
    linarith
  have hz3 : (7 / 16 * (d : ℝ)) ^ 3 / 6 ≤ Real.exp (7 / 16 * (d : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (7 / 16 * (d : ℝ)) (by linarith) 3
    have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf] at h
    exact h
  have hcz : 4 * K * ((d : ℝ) * d) ≤ (1 / 2 : ℝ) ^ (N + 2) * Real.exp (7 / 16 * (d : ℝ)) := by
    have h4a : 4 * K * ((d : ℝ) * d) ≤ (1 / 2 : ℝ) ^ (N + 2) * ((7 / 16 * (d : ℝ)) ^ 3 / 6) := by
      nlinarith [mul_le_mul_of_nonneg_left hdc (mul_nonneg hdnn hdnn)]
    exact h4a.trans (mul_le_mul_of_nonneg_left hz3 hc.le)
  exact gevrey_B_abstract G K ((1 / 2 : ℝ) ^ (N + 2)) (Real.exp (7 / 16 * (d : ℝ)))
    (Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2))) N d hG hK hz2
    (gevrey_exp_half_bound d _ hz2) hcz (gevrey_comb N d)

private lemma gevrey_summable_B (G K : ℝ) (N : ℕ) (hG : 0 ≤ G) (hK : 0 ≤ K) :
    Summable (fun d : ℕ => 2 * G * (1 + (d : ℝ)) ^ N * K ^ d * (d.factorial : ℝ)
      * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2))) := by
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 2) := by positivity
  have hg : Summable (fun d : ℕ => 2 * G * (1 / 4 : ℝ) ^ d) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable fun n : ℕ => (1 / 4 : ℝ) ^ n).mul_left (2 * G)
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈(4 * K * (6 * (16 / 7 : ℝ) ^ 3)) / (1 / 2 : ℝ) ^ (N + 2)⌉₊ + 3 :=
    ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop D] with d hdD
  have hd3 : (3 : ℝ) ≤ d := by
    have h3 : 3 ≤ d := by omega
    exact_mod_cast h3
  have hdc : 4 * K * (6 * (16 / 7 : ℝ) ^ 3) ≤ (d : ℝ) * (1 / 2 : ℝ) ^ (N + 2) := by
    have h1 : (4 * K * (6 * (16 / 7 : ℝ) ^ 3)) / (1 / 2 : ℝ) ^ (N + 2) ≤ (d : ℝ) := by
      have h2 : ⌈(4 * K * (6 * (16 / 7 : ℝ) ^ 3)) / (1 / 2 : ℝ) ^ (N + 2)⌉₊ ≤ d := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    exact (div_le_iff₀ hc).1 h1
  have hnn : 0 ≤ 2 * G * (1 + (d : ℝ)) ^ N * K ^ d * (d.factorial : ℝ)
      * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hG)
      (pow_nonneg (by positivity) N)) (pow_nonneg hK d)) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  exact gevrey_B_term_le G K N d hG hK hd3 hdc

/- Proof sketch. Split at `d ≤ 2 p Λ`. There `d! (2G/Λ)^d ≤ (2 G d / Λ)^d ≤ (4 p G)^d ≤ 2^{-d}` (`Nat.factorial_le_pow`-type bound `d! ≤ d^d`), so the term is `≤ 2 G (1 + d)^N 2^{-d}`. For `d > 2 p Λ`: `a - d ≤ (9/8) p Λ - d < -(7/16) d`, so `w d ≤ 2 exp (√2 sinh (-(7/16) d)) ≤ 2 exp (-(√2/2) (exp ((7/16) d) - 1))` and `d! (2G/Λ)^d ≤ d^d (2G/η)^d`; the product with `(1 + d)^N G` is summable and bounded by a constant depending on `G, N, η` only (`exp ((7/16) d)` eventually dominates `(d + N + 1) log (d + 2) + d log (2G/η + 1)`). Take `S` the sum of the two dominating series (`summable_of_nonneg_of_le`, `tsum_le_tsum`). -/
/-- A Gevrey-1 series `∑ (1 + d)^N G^{d+1} d! (2/Λ)^d w_d` whose weights are at most `2` and doubly exponentially small beyond a point `a ≤ (9/8) p Λ`, with `8 p G ≤ 1`, converges with a sum bounded uniformly in `Λ ≥ η`. -/
theorem gevrey_weighted_sum_bound (G p η : ℝ) (N : ℕ) (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1)
    (hη : 0 < η) : ∃ S : ℝ, ∀ (Λ a : ℝ) (w : ℕ → ℝ), η ≤ Λ → a ≤ 9 / 8 * p * Λ →
      (∀ d, 0 ≤ w d ∧ w d ≤ 2) → (∀ d : ℕ, a ≤ d → w d ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) →
      Summable (fun d : ℕ => (1 + d : ℝ) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d) ∧
        ∑' d : ℕ, (1 + d : ℝ) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d ≤ S := by
  refine ⟨∑' d : ℕ, (2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d
      + 2 * G * (1 + (d : ℝ)) ^ N * (2 * G / η) ^ d * (d.factorial : ℝ)
        * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2))), ?_⟩
  intro Λ a w hηΛ ha hwb hwa
  have hΛ : 0 < Λ := lt_of_lt_of_le hη hηΛ
  have hpΛ : 0 < p * Λ := mul_pos hp hΛ
  have hA := gevrey_summable_A G N hG.le
  have hB := gevrey_summable_B G (2 * G / η) N hG.le (div_nonneg (by linarith) hη.le)
  have hM := hA.add hB
  have hpt : ∀ d : ℕ, (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d
      ≤ 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d
        + 2 * G * (1 + (d : ℝ)) ^ N * (2 * G / η) ^ d * (d.factorial : ℝ)
          * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)) := by
    intro d
    have hA0 : 0 ≤ 2 * G * (1 + (d : ℝ)) ^ N * (1 / 2 : ℝ) ^ d :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hG.le) (pow_nonneg (by positivity) N))
        (pow_nonneg (by norm_num) d)
    have hB0 : 0 ≤ 2 * G * (1 + (d : ℝ)) ^ N * (2 * G / η) ^ d * (d.factorial : ℝ)
          * Real.exp (-((Real.exp (7 / 16 * (d : ℝ)) - 1) / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hG.le)
        (pow_nonneg (by positivity) N)) (pow_nonneg (div_nonneg (by linarith) hη.le) d))
        (Nat.cast_nonneg _)) (Real.exp_pos _).le
    by_cases h : (d : ℝ) ≤ 2 * p * Λ
    · have := gevrey_term_le_region_one G p Λ N d (w d) hG hp hpG hΛ h (hwb d).1 (hwb d).2
      linarith
    · have h' : 2 * p * Λ < (d : ℝ) := not_le.mp h
      have had : a ≤ (d : ℝ) := by linarith
      have := gevrey_term_le_region_two G p η Λ a N d (w d) hG hp hη hηΛ ha h' (hwb d).1
        (hwa d had)
      linarith
  have hf0 : ∀ d : ℕ, 0 ≤ (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d :=
    fun d => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) N)
      (pow_nonneg hG.le _)) (Nat.cast_nonneg _)) (pow_nonneg (div_nonneg (by norm_num) hΛ.le) _))
      (hwb d).1
  have hfs : Summable (fun d : ℕ => (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ)
      * (2 / Λ) ^ d * w d) :=
    Summable.of_nonneg_of_le hf0 hpt hM
  exact ⟨hfs, Summable.tsum_le_tsum hpt hfs hM⟩

end Hilbert16.OneRateLayers
