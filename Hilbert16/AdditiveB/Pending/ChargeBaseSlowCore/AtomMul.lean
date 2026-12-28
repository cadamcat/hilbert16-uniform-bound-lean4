import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerAffine
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # Products of atoms -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink
  chargeArguments chargeFringeTerm chargePrefactor)
open scoped BigOperators

/-- Factorial inequality `(d+1)! (c+1)! ≤ (d+c+1)!`. -/
private theorem atomMul_fact_mul_le (d c : ℕ) :
    (d + 1).factorial * (c + 1).factorial ≤ (d + c + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e1 : (d + 1 + 1).factorial = (d + 2) * (d + 1).factorial :=
      (Nat.factorial_succ (d + 1)).trans (by ring)
    have e2 : (d + 1 + c + 1).factorial = (d + c + 2) * (d + c + 1).factorial := by
      rw [show d + 1 + c + 1 = (d + c + 1) + 1 by ring]
      exact (Nat.factorial_succ (d + c + 1)).trans (by ring)
    rw [e1, e2, mul_assoc]
    calc (d + 2) * ((d + 1).factorial * (c + 1).factorial)
        ≤ (d + 2) * (d + c + 1).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ (d + c + 2) * (d + c + 1).factorial := Nat.mul_le_mul_right _ (by omega)

/-- The factorial sum `∑_{i ≤ j} i! (j - i)! ≤ 3 j!`. -/
private theorem atomMul_fact_sum_le (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), i.factorial * (j - i).factorial ≤ 3 * j.factorial := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hmid : ∀ i ∈ Finset.range n,
      (i + 1).factorial * (n + 1 - (i + 1)).factorial ≤ n.factorial := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h := atomMul_fact_mul_le i (n - i - 1)
    rw [show i + (n - i - 1) + 1 = n by omega] at h
    rw [show n + 1 - (i + 1) = n - i - 1 + 1 by omega]
    exact h
  have hsum := Finset.sum_le_sum hmid
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h3 : n * n.factorial ≤ (n + 1) * n.factorial := Nat.mul_le_mul_right _ (Nat.le_succ n)
  have h4 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, one_mul, mul_one]
  rw [h4]
  nlinarith [hsum, h3]

/-- Real form of the factorial sum bound. -/
private theorem atomMul_fact_sum_le_real (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) * ((j - i).factorial : ℝ) ≤
      3 * (j.factorial : ℝ) := by
  exact_mod_cast atomMul_fact_sum_le j

/-- Truncated Cauchy identity: the sum over the anti-diagonals `i + l = k < J` equals the sum over
`i < J`, `l < J - i`. -/
private theorem atomMul_trunc (J : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (k + 1), F i (k - i) =
      ∑ i ∈ Finset.range J, ∑ l ∈ Finset.range (J - i), F i l := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hstep : ∀ i ∈ Finset.range J, ∑ l ∈ Finset.range (J + 1 - i), F i l =
        ∑ l ∈ Finset.range (J - i), F i l + F i (J - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show J + 1 - i = (J - i) + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_range_succ (fun k => ∑ i ∈ Finset.range (k + 1), F i (k - i)) J, ih,
      Finset.sum_range_succ (fun i => ∑ l ∈ Finset.range (J + 1 - i), F i l) J,
      Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => F i (J - i)) J]
    simp only [Nat.sub_self, Nat.add_sub_cancel_left, Finset.sum_range_one]
    ring

/-- Product of two truncated power series in `x`: the truncated Cauchy product plus the
cross terms of total degree at least `J`. -/
private theorem atomMul_mul (J : ℕ) (A B : ℕ → ℂ) (x : ℂ) :
    (∑ s ∈ Finset.range J, A s * x ^ s) * (∑ t ∈ Finset.range J, B t * x ^ t) =
      ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1), A i * B (k - i) * x ^ k) +
        ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J, A s * B t * x ^ (s + t) := by
  have h1 : (∑ s ∈ Finset.range J, A s * x ^ s) * (∑ t ∈ Finset.range J, B t * x ^ t) =
      ∑ s ∈ Finset.range J, ∑ t ∈ Finset.range J, A s * B t * x ^ (s + t) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have h2 : ∀ s ∈ Finset.range J, ∑ t ∈ Finset.range J, A s * B t * x ^ (s + t) =
      ∑ t ∈ Finset.range (J - s), A s * B t * x ^ (s + t) +
        ∑ t ∈ Finset.Ico (J - s) J, A s * B t * x ^ (s + t) := fun s _ =>
    (Finset.sum_range_add_sum_Ico _ (Nat.sub_le J s)).symm
  have h3 := atomMul_trunc J (fun s t => A s * B t * x ^ (s + t))
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  congr 1
  rw [← h3]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.add_sub_of_le (by omega)]

/-- `J * J ≤ 2 * 2 ^ J`. -/
private theorem atomMul_sq_le (J : ℕ) : (J : ℝ) * J ≤ 2 * 2 ^ J := by
  have key : ∀ n : ℕ, n * n ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have e : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
      have e' : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      nlinarith [ih, hlt, e, e']
  have h := key J
  have e : (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J := by ring
  have h' : ((J * J : ℕ) : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith [e]

/-- `J * J * (1/4)^J ≤ 2 * (1/2)^J`. -/
private theorem atomMul_quarter_le (J : ℕ) :
    (J : ℝ) * J * (1 / 4) ^ J ≤ 2 * (1 / 2) ^ J := by
  have h := atomMul_sq_le J
  have e : (2 : ℝ) ^ J * (1 / 4) ^ J = (1 / 2) ^ J := by
    rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
  calc (J : ℝ) * J * (1 / 4) ^ J ≤ 2 * 2 ^ J * (1 / 4) ^ J := mul_le_mul_of_nonneg_right h h4
    _ = 2 * (2 ^ J * (1 / 4) ^ J) := by ring
    _ = 2 * (1 / 2) ^ J := by rw [e]

/-- Half power bounded by a decaying exponential. -/
private theorem atomMul_half_pow_le (J : ℕ) {x : ℝ} (hx : x ≤ 2 * J) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2 / 2 * x)) := by
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [← hexp, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hx hl.le]

/-- A single scalar estimate for a cross term of degree at least `J`. -/
private theorem atomMul_scalar (J s t : ℕ) (hs : s < J) (ht : t < J) (hJ : J ≤ s + t)
    {G y p : ℝ} (hG : 0 ≤ G)
    (hy : 0 ≤ y) (hp : p * G ≤ 1 / 8) (hJy : (J : ℝ) * y ≤ p) :
    (s.factorial : ℝ) * (t.factorial : ℝ) * (G * y) ^ (s + t) ≤ (1 / 4 : ℝ) ^ J := by
  have hfac : s.factorial * t.factorial ≤ (s + t).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add s t)
  have hpow : (s + t).factorial ≤ (2 * J) ^ (s + t) :=
    (Nat.factorial_le_pow (s + t)).trans (Nat.pow_le_pow_left (by omega) _)
  have hnat : s.factorial * t.factorial ≤ (2 * J) ^ (s + t) := hfac.trans hpow
  have hreal : (s.factorial : ℝ) * (t.factorial : ℝ) ≤ (2 * (J : ℝ)) ^ (s + t) := by
    exact_mod_cast hnat
  have h2 : 2 * (J : ℝ) * (G * y) ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hJy hG]
  calc (s.factorial : ℝ) * (t.factorial : ℝ) * (G * y) ^ (s + t)
      ≤ (2 * (J : ℝ)) ^ (s + t) * (G * y) ^ (s + t) :=
        mul_le_mul_of_nonneg_right hreal (pow_nonneg (mul_nonneg hG hy) _)
    _ = (2 * (J : ℝ) * (G * y)) ^ (s + t) := (mul_pow _ _ _).symm
    _ ≤ (1 / 4 : ℝ) ^ (s + t) :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg hG hy)) h2 _
    _ ≤ (1 / 4 : ℝ) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ

/-- Cross terms of degree at least `J` in the product of two series with factorial growth. -/
private theorem atomMul_cross (J : ℕ) {G p : ℝ} (hG : 0 ≤ G) (hp : p * G ≤ 1 / 8)
    {x : ℂ} (hx : (J : ℝ) * ‖x‖ ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (A B : ℕ → ℂ) (hA : ∀ s, ‖A s‖ ≤ α * (G ^ s * (s.factorial : ℝ)))
    (hB : ∀ t, ‖B t‖ ≤ β * (G ^ t * (t.factorial : ℝ))) :
    ‖∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J, A s * B t * x ^ (s + t)‖ ≤
      (J : ℝ) * J * (α * β * (1 / 4) ^ J) := by
  refine (norm_sum_le _ _).trans ?_
  have hs : ∀ s ∈ Finset.range J,
      ‖∑ t ∈ Finset.Ico (J - s) J, A s * B t * x ^ (s + t)‖ ≤ (J : ℝ) * (α * β * (1 / 4) ^ J) := by
    intro s hs
    rw [Finset.mem_range] at hs
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ t ∈ Finset.Ico (J - s) J, ‖A s * B t * x ^ (s + t)‖ ≤ α * β * (1 / 4) ^ J := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      rw [norm_mul, norm_mul, norm_pow]
      have hsc := atomMul_scalar J s t hs ht.2 (by omega) hG (norm_nonneg x) hp hx
      have hprod : ‖A s‖ * ‖B t‖ ≤ (α * (G ^ s * (s.factorial : ℝ))) *
          (β * (G ^ t * (t.factorial : ℝ))) :=
        mul_le_mul (hA s) (hB t) (norm_nonneg _)
          (mul_nonneg hα (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)))
      calc ‖A s‖ * ‖B t‖ * ‖x‖ ^ (s + t)
          ≤ (α * (G ^ s * (s.factorial : ℝ))) * (β * (G ^ t * (t.factorial : ℝ))) *
              ‖x‖ ^ (s + t) := mul_le_mul_of_nonneg_right hprod (pow_nonneg (norm_nonneg x) _)
        _ = α * β * ((s.factorial : ℝ) * (t.factorial : ℝ) * (G * ‖x‖) ^ (s + t)) := by ring
        _ ≤ α * β * (1 / 4) ^ J := mul_le_mul_of_nonneg_left hsc (mul_nonneg hα hβ)
    have hc : (Finset.Ico (J - s) J).card ≤ J := by
      rw [Nat.card_Ico]; omega
    calc ∑ t ∈ Finset.Ico (J - s) J, ‖A s * B t * x ^ (s + t)‖
        ≤ ∑ t ∈ Finset.Ico (J - s) J, α * β * (1 / 4) ^ J := Finset.sum_le_sum ht
      _ = ((Finset.Ico (J - s) J).card : ℝ) * (α * β * (1 / 4) ^ J) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) * (α * β * (1 / 4) ^ J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
            (mul_nonneg (mul_nonneg hα hβ) (pow_nonneg (by norm_num) _))
  calc ∑ s ∈ Finset.range J, ‖∑ t ∈ Finset.Ico (J - s) J, A s * B t * x ^ (s + t)‖
      ≤ ∑ s ∈ Finset.range J, (J : ℝ) * (α * β * (1 / 4) ^ J) := Finset.sum_le_sum hs
    _ = (J : ℝ) * J * (α * β * (1 / 4) ^ J) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Sum of the factorial-scaled geometric terms of a truncated series, bounded by `2`. -/
private theorem atomMul_sum_le (J : ℕ) {G p y : ℝ} (hG : 0 ≤ G) (hp : p * G ≤ 1 / 8)
    (hy : 0 ≤ y) (hJy : (J : ℝ) * y ≤ p) :
    ∑ k ∈ Finset.range J, G ^ k * (k.factorial : ℝ) * y ^ k ≤ 2 := by
  have hterm : ∀ k ∈ Finset.range J, G ^ k * (k.factorial : ℝ) * y ^ k ≤ (1 / 2 : ℝ) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hf : (k.factorial : ℝ) ≤ (J : ℝ) ^ k := by
      have : k.factorial ≤ J ^ k :=
        (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (by omega) k)
      exact_mod_cast this
    have h1 : G ^ k * (k.factorial : ℝ) * y ^ k ≤ (G * ((J : ℝ) * y)) ^ k := by
      calc G ^ k * (k.factorial : ℝ) * y ^ k ≤ G ^ k * (J : ℝ) ^ k * y ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (pow_nonneg hG _))
              (pow_nonneg hy _)
        _ = (G * ((J : ℝ) * y)) ^ k := by rw [mul_pow, mul_pow]; ring
    have h2 : G * ((J : ℝ) * y) ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hJy hG]
    exact h1.trans (pow_le_pow_left₀ (mul_nonneg hG (mul_nonneg (Nat.cast_nonneg _) hy)) h2 k)
  calc ∑ k ∈ Finset.range J, G ^ k * (k.factorial : ℝ) * y ^ k
      ≤ ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ 2 := sum_geometric_two_le J

/-- Exponent growth: `9 G^(n+2) ≤ (9 G^2)^(n+1)` for `1 ≤ G`. -/
private theorem atomMul_pow_le {G : ℝ} (hG : 1 ≤ G) (n : ℕ) :
    9 * G ^ (n + 2) ≤ (9 * G ^ 2) ^ (n + 1) := by
  have h1 : G ^ (n + 2) ≤ G ^ (2 * n + 2) := pow_le_pow_right₀ hG (by omega)
  have h2 : (9 * G ^ 2) ^ (n + 1) = 9 ^ (n + 1) * G ^ (2 * n + 2) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  have h3 : (9 : ℝ) ≤ 9 ^ (n + 1) := by
    calc (9 : ℝ) = 9 ^ 1 := by norm_num
      _ ≤ 9 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : 0 ≤ G ^ (2 * n + 2) := pow_nonneg (by linarith) _
  rw [h2]
  nlinarith [h1, h3, h4]

/-- A point of the clock room has nonzero inner argument. -/
private theorem atomMul_inner_ne_zero {θ α : ℝ} {upper : Bool} {q : ℂ}
    (hq : q ∈ additiveInnerRoom θ α upper) : q ≠ 0 := by
  rintro rfl
  simp only [additiveInnerRoom, Set.mem_setOf_eq] at hq
  have h := hq.2
  cases upper <;> simp at h

private theorem atomMul_formal_pointwise {G p d₁ C₁ d₂ C₂ : ℝ}
    (hGone : 1 ≤ G) (hp : 0 < p) (hpG : p * G ≤ 1 / 8)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (A B : ℕ → ℂ) (AF BF : ℕ → ℕ → ℂ)
    (j : ℕ) (q : ℂ) (J : ℕ) (hq0 : 0 < ‖q‖)
    (hJ₁ : p * ‖q‖ ≤ 2 * (J : ℝ)) (hJ₂ : (J : ℝ) ≤ p * ‖q‖)
    (hBn : ∀ l, ‖B l‖ ≤ G ^ (l + 1) * (l.factorial : ℝ))
    (hA'n : ∀ i k, ‖AF i k‖ ≤ G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)))
    (hB'n : ∀ l k, ‖BF l k‖ ≤ G ^ (l + 1) * (l.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)))
    (hRawA : ∀ i, ‖A i - ∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k‖ ≤
      C₁ * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)))
    (hRawB : ∀ l, ‖B l - ∑ k ∈ Finset.range J, BF l k * q⁻¹ ^ k‖ ≤
      C₂ * G ^ (l + 1) * (l.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖))) :
    ‖(∑ i ∈ Finset.range (j + 1), A i * B (j - i)) -
        ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
          AF i k' * BF (j - i) (k - k')) * q⁻¹ ^ k‖ ≤
      3 * (C₁ + 2 * C₂ + 2) * (G ^ (j + 2) * (j.factorial : ℝ)) *
        Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖q‖)) := by
  have hG0 : 0 ≤ G := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : 0 < min (min d₁ d₂) (Real.log 2 * p / 2) :=
    lt_min (lt_min hd₁ hd₂) (div_pos (mul_pos hl hp) two_pos)
  have hmd₁ : min (min d₁ d₂) (Real.log 2 * p / 2) ≤ d₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hmd₂ : min (min d₁ d₂) (Real.log 2 * p / 2) ≤ d₂ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hmh : min (min d₁ d₂) (Real.log 2 * p / 2) ≤ Real.log 2 * p / 2 := min_le_right _ _
  set m : ℝ := min (min d₁ d₂) (Real.log 2 * p / 2) with hm
  set e : ℝ := Real.exp (-(m * ‖q‖)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hE₁ : Real.exp (-(d₁ * ‖q‖)) ≤ e :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hmd₁ (norm_nonneg q)])
  have hE₂ : Real.exp (-(d₂ * ‖q‖)) ≤ e :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hmd₂ (norm_nonneg q)])
  have hhalf : (1 / 2 : ℝ) ^ J ≤ e := by
    refine (atomMul_half_pow_le J hJ₁).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hmh (norm_nonneg q)]
  have hx : (J : ℝ) * ‖q⁻¹‖ ≤ p := by
    rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hq0]
    linarith
  have hE : ∀ i : ℕ, ‖A i - ∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k‖ ≤
      C₁ * G ^ (i + 1) * (i.factorial : ℝ) * e := fun i =>
    (hRawA i).trans
      (mul_le_mul_of_nonneg_left hE₁
        (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hG0 _)) (Nat.cast_nonneg _)))
  have hF : ∀ l : ℕ, ‖B l - ∑ k ∈ Finset.range J, BF l k * q⁻¹ ^ k‖ ≤
      C₂ * G ^ (l + 1) * (l.factorial : ℝ) * e := fun l =>
    (hRawB l).trans
      (mul_le_mul_of_nonneg_left hE₂
        (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hG0 _)) (Nat.cast_nonneg _)))
  have hAh : ∀ i : ℕ, ‖∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k‖ ≤
      2 * (G ^ (i + 1) * (i.factorial : ℝ)) := by
    intro i
    have hsum := atomMul_sum_le J hG0 hpG (norm_nonneg (q⁻¹)) hx
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range J, ‖AF i k * q⁻¹ ^ k‖
        ≤ ∑ k ∈ Finset.range J,
            (G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ k * (k.factorial : ℝ) * ‖q⁻¹‖ ^ k) := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul, norm_pow]
          calc ‖AF i k‖ * ‖q⁻¹‖ ^ k
              ≤ (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ))) * ‖q⁻¹‖ ^ k :=
                mul_le_mul_of_nonneg_right (hA'n i k) (pow_nonneg (norm_nonneg _) _)
            _ = (G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ k * (k.factorial : ℝ) * ‖q⁻¹‖ ^ k) := by
                ring
      _ = (G ^ (i + 1) * (i.factorial : ℝ)) *
            ∑ k ∈ Finset.range J, G ^ k * (k.factorial : ℝ) * ‖q⁻¹‖ ^ k := by
          rw [Finset.mul_sum]
      _ ≤ (G ^ (i + 1) * (i.factorial : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _))
      _ = 2 * (G ^ (i + 1) * (i.factorial : ℝ)) := by ring
  -- cross terms of degree at least `J` in the `q⁻¹` variable
  have hcross : ∀ i l : ℕ, ‖∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
      AF i s * BF l t * q⁻¹ ^ (s + t)‖ ≤
      2 * e * ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ (l + 1) * (l.factorial : ℝ))) := by
    intro i l
    have hα : 0 ≤ G ^ (i + 1) * (i.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    have hβ : 0 ≤ G ^ (l + 1) * (l.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    have h := atomMul_cross J hG0 hpG hx hα hβ (fun s => AF i s)
      (fun t => BF l t) (fun s => hA'n i s) (fun t => hB'n l t)
    refine h.trans ?_
    have hq4 := atomMul_quarter_le J
    calc (J : ℝ) * J * (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ (l + 1) * (l.factorial : ℝ)) *
            (1 / 4) ^ J)
        = (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ (l + 1) * (l.factorial : ℝ))) *
            ((J : ℝ) * J * (1 / 4) ^ J) := by ring
      _ ≤ (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ (l + 1) * (l.factorial : ℝ))) *
            (2 * (1 / 2) ^ J) := mul_le_mul_of_nonneg_left hq4 (mul_nonneg hα hβ)
      _ ≤ (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ (l + 1) * (l.factorial : ℝ))) * (2 * e) :=
          mul_le_mul_of_nonneg_left (by linarith [hhalf]) (mul_nonneg hα hβ)
      _ = 2 * e * ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ (l + 1) * (l.factorial : ℝ))) := by
          ring
  -- the term of index `i`: the product of the outer coefficients minus the truncated expansion
  have hD : ∀ i ∈ Finset.range (j + 1),
      ‖A i * B (j - i) -
          ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
            AF i k' * BF (j - i) (k - k') * q⁻¹ ^ k‖ ≤
        (C₁ + 2 * C₂ + 2) * e *
          ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ))) := by
    intro i _
    have hprod := atomMul_mul J (fun k' => AF i k')
      (fun k' => BF (j - i) k') q⁻¹
    have hprod' : (∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
        (∑ k ∈ Finset.range J, BF (j - i) k * q⁻¹ ^ k) =
        (∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
          AF i k' * BF (j - i) (k - k') * q⁻¹ ^ k) +
        ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
          AF i s * BF (j - i) t * q⁻¹ ^ (s + t) := hprod
    have hid : A i * B (j - i) -
        ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
          AF i k' * BF (j - i) (k - k') * q⁻¹ ^ k =
        (A i - ∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
            B (j - i) +
          (∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
            (B (j - i) - ∑ k ∈ Finset.range J, BF (j - i) k * q⁻¹ ^ k) +
          ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
            AF i s * BF (j - i) t * q⁻¹ ^ (s + t) := by
      linear_combination hprod'
    rw [hid]
    have h1 : ‖(A i - ∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
        B (j - i)‖ ≤
        C₁ * G ^ (i + 1) * (i.factorial : ℝ) * e * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul (hE i) (hBn (j - i)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hG0 _)) (Nat.cast_nonneg _)) he0)
    have h2 : ‖(∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
        (B (j - i) - ∑ k ∈ Finset.range J, BF (j - i) k * q⁻¹ ^ k)‖ ≤
        2 * (G ^ (i + 1) * (i.factorial : ℝ)) *
          (C₂ * G ^ ((j - i) + 1) * ((j - i).factorial : ℝ) * e) := by
      rw [norm_mul]
      exact mul_le_mul (hAh i) (hF (j - i)) (norm_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)))
    have h3 := hcross i (j - i)
    calc _ ≤ ‖(A i - ∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
            B (j - i)‖ +
          ‖(∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k) *
            (B (j - i) - ∑ k ∈ Finset.range J, BF (j - i) k * q⁻¹ ^ k)‖ +
          ‖∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
            AF i s * BF (j - i) t * q⁻¹ ^ (s + t)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C₁ * G ^ (i + 1) * (i.factorial : ℝ) * e * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ)) +
          2 * (G ^ (i + 1) * (i.factorial : ℝ)) *
            (C₂ * G ^ ((j - i) + 1) * ((j - i).factorial : ℝ) * e) +
          2 * e * ((G ^ (i + 1) * (i.factorial : ℝ)) *
            (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ))) :=
        add_le_add (add_le_add h1 h2) h3
      _ = (C₁ + 2 * C₂ + 2) * e *
          ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ))) := by
        ring
  -- splitting the sum over `i` and combining the bounds
  have hsplit : (∑ i ∈ Finset.range (j + 1), A i * B (j - i)) -
      ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
        AF i k' * BF (j - i) (k - k')) * q⁻¹ ^ k =
      ∑ i ∈ Finset.range (j + 1), (A i * B (j - i) -
        ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
          AF i k' * BF (j - i) (k - k') * q⁻¹ ^ k) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsplit]
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), ‖A i * B (j - i) -
          ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
            AF i k' * BF (j - i) (k - k') * q⁻¹ ^ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (C₁ + 2 * C₂ + 2) * e *
          ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ))) :=
        Finset.sum_le_sum hD
    _ = (C₁ + 2 * C₂ + 2) * e * (G ^ (j + 2) *
          ∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) * ((j - i).factorial : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show G ^ (i + 1) * (i.factorial : ℝ) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ)) =
          G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) by
          rw [show G ^ (j + 2) = G ^ (i + 1) * G ^ ((j - i) + 1) by
            rw [← pow_add]; congr 1; omega]
          ring]
    _ ≤ (C₁ + 2 * C₂ + 2) * e * (G ^ (j + 2) * (3 * (j.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (atomMul_fact_sum_le_real j) (pow_nonneg hG0 _))
          (mul_nonneg (by linarith) he0)
    _ = 3 * (C₁ + 2 * C₂ + 2) * (G ^ (j + 2) * (j.factorial : ℝ)) * e := by ring

private theorem atomMul_link_pointwise {G p d₁ C₁ d₂ C₂ : ℝ}
    (hGone : 1 ≤ G) (hp : 0 < p) (hpG : p * G ≤ 1 / 8)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (f₁ f₂ : ℂ) (A B : ℕ → ℂ) (Q : ℂ) (J : ℕ)
    (hQpos : 0 < ‖Q‖) (hJ₁ : p * ‖Q‖ ≤ 2 * (J : ℝ)) (hJ₂ : (J : ℝ) ≤ p * ‖Q‖)
    (hAn : ∀ s, ‖A s‖ ≤ G * (G ^ s * (s.factorial : ℝ)))
    (hBn : ∀ t, ‖B t‖ ≤ G * (G ^ t * (t.factorial : ℝ)))
    (hf₁ : ‖f₁ - ∑ s ∈ Finset.range J, A s * Q⁻¹ ^ s‖ ≤ C₁ * Real.exp (-(d₁ * ‖Q‖)))
    (hf₂ : ‖f₂ - ∑ s ∈ Finset.range J, B s * Q⁻¹ ^ s‖ ≤ C₂ * Real.exp (-(d₂ * ‖Q‖))) :
    ‖f₁ * f₂ - ∑ j ∈ Finset.range J,
        (∑ i ∈ Finset.range (j + 1), A i * B (j - i)) * Q⁻¹ ^ j‖ ≤
      (C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2) *
        Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖Q‖)) := by
  have hG0 : 0 ≤ G := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (J : ℝ) * ‖Q⁻¹‖ ≤ p := by
    rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hQpos]
    linarith
  have hm0 : 0 < min (min d₁ d₂) (Real.log 2 * p / 2) :=
    lt_min (lt_min hd₁ hd₂) (div_pos (mul_pos hl hp) two_pos)
  have hmd₁ : min (min d₁ d₂) (Real.log 2 * p / 2) ≤ d₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hmd₂ : min (min d₁ d₂) (Real.log 2 * p / 2) ≤ d₂ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hmh : min (min d₁ d₂) (Real.log 2 * p / 2) ≤ Real.log 2 * p / 2 := min_le_right _ _
  set m : ℝ := min (min d₁ d₂) (Real.log 2 * p / 2) with hm
  set e : ℝ := Real.exp (-(m * ‖Q‖)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hE₁ : Real.exp (-(d₁ * ‖Q‖)) ≤ e :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hmd₁ (norm_nonneg Q)])
  have hE₂ : Real.exp (-(d₂ * ‖Q‖)) ≤ e :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hmd₂ (norm_nonneg Q)])
  have hE₂one : Real.exp (-(d₂ * ‖Q‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hd₂ hQpos])
  have hhalf : (1 / 2 : ℝ) ^ J ≤ e := by
    refine (atomMul_half_pow_le J hJ₁).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hmh (norm_nonneg Q)]
  have hS1 : ‖∑ s ∈ Finset.range J, A s * Q⁻¹ ^ s‖ ≤ 2 * G := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s ∈ Finset.range J, ‖A s * Q⁻¹ ^ s‖
        ≤ ∑ s ∈ Finset.range J, G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by
          apply Finset.sum_le_sum
          intro s _
          rw [norm_mul, norm_pow]
          calc ‖A s‖ * ‖Q⁻¹‖ ^ s
              ≤ (G * (G ^ s * (s.factorial : ℝ))) * ‖Q⁻¹‖ ^ s :=
                mul_le_mul_of_nonneg_right (hAn s) (pow_nonneg (norm_nonneg _) _)
            _ = G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by ring
      _ = G * ∑ s ∈ Finset.range J, G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s := by
          rw [Finset.mul_sum]
      _ ≤ G * 2 := mul_le_mul_of_nonneg_left (atomMul_sum_le J hG0 hpG (norm_nonneg _) hx) hG0
      _ = 2 * G := by ring
  have hS2 : ‖∑ s ∈ Finset.range J, B s * Q⁻¹ ^ s‖ ≤ 2 * G := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s ∈ Finset.range J, ‖B s * Q⁻¹ ^ s‖
        ≤ ∑ s ∈ Finset.range J, G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by
          apply Finset.sum_le_sum
          intro s _
          rw [norm_mul, norm_pow]
          calc ‖B s‖ * ‖Q⁻¹‖ ^ s
              ≤ (G * (G ^ s * (s.factorial : ℝ))) * ‖Q⁻¹‖ ^ s :=
                mul_le_mul_of_nonneg_right (hBn s) (pow_nonneg (norm_nonneg _) _)
            _ = G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by ring
      _ = G * ∑ s ∈ Finset.range J, G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s := by
          rw [Finset.mul_sum]
      _ ≤ G * 2 := mul_le_mul_of_nonneg_left (atomMul_sum_le J hG0 hpG (norm_nonneg _) hx) hG0
      _ = 2 * G := by ring
  have hX : ‖∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
      A s * B t * Q⁻¹ ^ (s + t)‖ ≤
      (J : ℝ) * J * (G * G * (1 / 4) ^ J) :=
    atomMul_cross J hG0 hpG hx hG0 hG0 (fun s => A s)
      (fun t => B t) hAn hBn
  have hprod := atomMul_mul J (fun s => A s)
    (fun t => B t) Q⁻¹
  have htrunc : ∑ j ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1),
      A i * B (j - i)) *
        Q⁻¹ ^ j =
      ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1),
        A i * B (k - i) *
          Q⁻¹ ^ k) := by
    simp only [Finset.sum_mul]
  rw [htrunc]
  set S₁ := ∑ s ∈ Finset.range J, A s * Q⁻¹ ^ s with hS₁def
  set S₂ := ∑ s ∈ Finset.range J, B s * Q⁻¹ ^ s with hS₂def
  set X := ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
      A s * B t *
        Q⁻¹ ^ (s + t) with hXdef
  set T := ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1),
      A i * B (k - i) *
        Q⁻¹ ^ k) with hTdef
  have hprod' : S₁ * S₂ = T + X := hprod
  have hid : f₁ * f₂ - T =
      (f₁ - S₁) * f₂ + S₁ * (f₂ - S₂) + X := by
    linear_combination hprod'
  rw [hid]
  have hA_bd : ‖(f₁ - S₁) * f₂‖ ≤ C₁ * e * (2 * G + C₂) := by
    rw [norm_mul]
    have hf₂n : ‖f₂‖ ≤ 2 * G + C₂ := by
      have hsplit2 : f₂ = S₂ + (f₂ - S₂) := by ring
      have hdiff : ‖f₂ - S₂‖ ≤ C₂ := hf₂.trans (mul_le_of_le_one_right hC₂ hE₂one)
      calc ‖f₂‖ = ‖S₂ + (f₂ - S₂)‖ := by rw [← hsplit2]
        _ ≤ ‖S₂‖ + ‖f₂ - S₂‖ := norm_add_le _ _
        _ ≤ 2 * G + C₂ := by linarith
    calc ‖f₁ - S₁‖ * ‖f₂‖ ≤ (C₁ * e) * (2 * G + C₂) :=
          mul_le_mul (hf₁.trans (mul_le_mul_of_nonneg_left hE₁ hC₁)) hf₂n (norm_nonneg _)
            (mul_nonneg hC₁ he0)
      _ = C₁ * e * (2 * G + C₂) := by ring
  have hB_bd : ‖S₁ * (f₂ - S₂)‖ ≤ 2 * G * (C₂ * e) := by
    rw [norm_mul]
    exact mul_le_mul hS1 (hf₂.trans (mul_le_mul_of_nonneg_left hE₂ hC₂)) (norm_nonneg _)
      (by linarith)
  have hR_bd : ‖X‖ ≤ 2 * G ^ 2 * e := by
    calc ‖X‖ ≤ (J : ℝ) * J * (G * G * (1 / 4) ^ J) := hX
      _ = (G * G) * ((J : ℝ) * J * (1 / 4) ^ J) := by ring
      _ ≤ (G * G) * (2 * (1 / 2) ^ J) :=
          mul_le_mul_of_nonneg_left (atomMul_quarter_le J) (mul_nonneg hG0 hG0)
      _ ≤ (G * G) * (2 * e) :=
          mul_le_mul_of_nonneg_left (by linarith [hhalf]) (mul_nonneg hG0 hG0)
      _ = 2 * G ^ 2 * e := by ring
  calc ‖(f₁ - S₁) * f₂ + S₁ * (f₂ - S₂) + X‖
      ≤ ‖(f₁ - S₁) * f₂‖ + ‖S₁ * (f₂ - S₂)‖ + ‖X‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C₁ * e * (2 * G + C₂) + 2 * G * (C₂ * e) + 2 * G ^ 2 * e :=
        add_le_add (add_le_add hA_bd hB_bd) hR_bd
    _ = (C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2) * e := by ring

/-- A ball of radius `2 r` lies in a ball of any radius `F` with `4 r < F`. -/
private theorem atomMul_ball_mem {r F : ℝ} (hF : 4 * r < F) {ζ : Fin 5 → ℂ}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r)) : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) F := by
  rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
  linarith [norm_nonneg ζ]

/-- Scaling a half-radius displacement by `ρ⁻¹` lands in the closed disc of radius `1/2`. -/
private theorem atomMul_half_scale {ρ : ℝ} (hρ : 0 < ρ) {z c : ℂ} (hz : ‖z - c‖ ≤ ρ / 2) :
    ‖(ρ⁻¹ : ℂ) * (z - c)‖ ≤ 1 / 2 := by
  rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρ)]
  have hle : ρ⁻¹ * ‖z - c‖ ≤ ρ⁻¹ * (ρ / 2) :=
    mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hρ.le)
  have hhalf : ρ⁻¹ * (ρ / 2) = 1 / 2 := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul, inv_eq_one_div]
  linarith

/-- The affine chart `c + ρ · (ρ⁻¹ · (z - c))` is the identity. -/
private theorem atomMul_affine_cancel {ρ : ℝ} (hρ : ρ ≠ 0) (c z : ℂ) :
    c + (ρ : ℂ) * ((ρ⁻¹ : ℂ) * (z - c)) = z := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hmul : (ρ : ℂ) * (ρ⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hρc
  calc c + (ρ : ℂ) * ((ρ⁻¹ : ℂ) * (z - c))
      = c + ((ρ : ℂ) * (ρ⁻¹ : ℂ)) * (z - c) := by rw [mul_assoc]
    _ = c + (1 : ℂ) * (z - c) := by rw [hmul]
    _ = z := by ring

/-- Embed a slot of length `m` into a slot of length `n` by the affine chart `v ↦ c + ρ v`. -/
private def atomAff {m n : ℕ} (c : ComplexSpace m) (ρ : ℝ) (incl : Fin m → Fin n)
    (v : ComplexSpace n) : ComplexSpace m :=
  fun i => c i + (ρ : ℂ) * v (incl i)

private theorem atomAff_analytic {m n : ℕ} (c : ComplexSpace m) (ρ : ℝ) (incl : Fin m → Fin n) :
    AnalyticOnNhd ℂ (atomAff c ρ incl) Set.univ := by
  refine AnalyticOnNhd.pi fun i => ?_
  have hproj : AnalyticOnNhd ℂ (fun v : ComplexSpace n => v (incl i)) Set.univ := by
    have heq : (fun v : ComplexSpace n => v (incl i)) =
        (ContinuousLinearMap.proj (R := ℂ) (incl i) : ComplexSpace n →L[ℂ] ℂ) := by
      ext v
      rfl
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℂ) (incl i) : ComplexSpace n →L[ℂ] ℂ).analyticOnNhd
      Set.univ
  have hmul : AnalyticOnNhd ℂ (fun v : ComplexSpace n => (ρ : ℂ) * v (incl i)) Set.univ :=
    (analyticOnNhd_const (v := (ρ : ℂ))).mul hproj
  have heq : (fun v : ComplexSpace n => atomAff c ρ incl v i) =
      (fun _ : ComplexSpace n => c i) + fun v => (ρ : ℂ) * v (incl i) := by
    ext v
    simp [atomAff, Pi.add_apply]
  rw [heq]
  exact (analyticOnNhd_const (v := c i)).add hmul

private theorem atomAff_mem_ball {m n : ℕ} {c : ComplexSpace m} {ρ : ℝ} (hρ : 0 < ρ)
    {incl : Fin m → Fin n} {v : ComplexSpace n}
    (hv : v ∈ Metric.ball (0 : ComplexSpace n) 1) :
    atomAff c ρ incl v ∈ Metric.ball c ρ := by
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
  intro i
  have hvlt : ‖v‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact hv
  have hcoord : ‖v (incl i)‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm v (incl i)) hvlt
  rw [Pi.sub_apply]
  simp only [atomAff]
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hcoord hρ) (mul_one ρ)

/-- Cauchy product of two slotted outer series, evaluated on the concatenated slot. -/
private def atomMulOuter {a m₁ m₂ : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O₁ : SlowChargeOuterSlots m₁ r θ₀ α₀ room upper)
    (O₂ : SlowChargeOuterSlots m₂ r θ₀ α₀ room upper) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (v : ComplexSpace (m₁ + m₂)) : ℂ :=
  ∑ i ∈ Finset.range (j + 1),
    O₁.outer i q ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m₂) v) *
      O₂.outer (j - i) q ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m₁) v)

/-- Double Cauchy product of the `q⁻¹` expansions. -/
private def atomMulFormal {a m₁ m₂ : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O₁ : SlowChargeOuterSlots m₁ r θ₀ α₀ room upper)
    (O₂ : SlowChargeOuterSlots m₂ r θ₀ α₀ room upper) (j k : ℕ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (v : ComplexSpace (m₁ + m₂)) : ℂ :=
  ∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
    O₁.outerFormal i k' ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m₂) v) *
      O₂.outerFormal (j - i) (k - k') ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m₁) v)

private theorem atomMul_outer_coeff {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) {G : ℝ} (hG : O.gevrey ≤ G)
    {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a} {u : ComplexSpace m}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    (hu : u ∈ Metric.ball O.center O.radius) (i : ℕ) :
    ‖O.outer i q ζ w u‖ ≤ G ^ (i + 1) * (i.factorial : ℝ) := by
  have hgev0 : 0 ≤ O.gevrey := le_trans zero_le_one O.one_le_gevrey
  exact (O.outer_bound i q ζ w u hq hζ hw hu).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgev0 hG _) (Nat.cast_nonneg _))

private theorem atomMul_formal_coeff {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) {G : ℝ} (hG : O.gevrey ≤ G)
    {ζ : Fin 5 → ℂ} {w : ComplexSpace a} {u : ComplexSpace m}
    (hζ : ζ ∈ Metric.ball 0 O.formalRadius) (hw : w ∈ room) (hu : u ∈ Metric.ball O.center O.radius)
    (i k : ℕ) :
    ‖O.outerFormal i k ζ w u‖ ≤
      G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := by
  have hgev0 : 0 ≤ O.gevrey := le_trans zero_le_one O.one_le_gevrey
  have h := O.outerFormal_bound i k ζ w u hζ hw hu
  calc ‖O.outerFormal i k ζ w u‖
      ≤ O.gevrey ^ (i + k + 1) * (i.factorial : ℝ) * (k.factorial : ℝ) := h
    _ ≤ G ^ (i + k + 1) * (i.factorial : ℝ) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgev0 hG _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := by
        rw [show G ^ (i + k + 1) = G ^ (i + 1) * G ^ k by rw [← pow_add]; congr 1; omega]
        ring

private theorem atomMul_cauchy_bound {G : ℝ} (hGone : 1 ≤ G) (hG0 : 0 ≤ G)
    (A B : ℕ → ℂ) (j : ℕ)
    (hA : ∀ i, ‖A i‖ ≤ G ^ (i + 1) * (i.factorial : ℝ))
    (hB : ∀ l, ‖B l‖ ≤ G ^ (l + 1) * (l.factorial : ℝ)) :
    ‖∑ i ∈ Finset.range (j + 1), A i * B (j - i)‖ ≤
      (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1), ‖A i * B (j - i)‖ ≤
      G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul]
    have hpow : G ^ (j + 2) = G ^ (i + 1) * G ^ ((j - i) + 1) := by
      rw [← pow_add]; congr 1; omega
    calc ‖A i‖ * ‖B (j - i)‖
        ≤ (G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ)) :=
          mul_le_mul (hA i) (hB (j - i)) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _))
      _ = G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) := by
          rw [hpow]; ring
  calc ∑ i ∈ Finset.range (j + 1), ‖A i * B (j - i)‖
      ≤ ∑ i ∈ Finset.range (j + 1), G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = G ^ (j + 2) * ∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) * ((j - i).factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ G ^ (j + 2) * (3 * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (atomMul_fact_sum_le_real j) (pow_nonneg hG0 _)
    _ ≤ (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
        have h9 := atomMul_pow_le hGone j
        have hf : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
        have hG' : 0 ≤ G ^ (j + 2) := pow_nonneg hG0 _
        nlinarith [mul_le_mul_of_nonneg_right h9 hf, mul_nonneg hG' hf]

private theorem atomMul_formal_bound {G : ℝ} (hGone : 1 ≤ G) (hG0 : 0 ≤ G)
    (AF BF : ℕ → ℕ → ℂ) (j k : ℕ)
    (hA : ∀ i k', ‖AF i k'‖ ≤ G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k' * (k'.factorial : ℝ)))
    (hB : ∀ l k', ‖BF l k'‖ ≤ G ^ (l + 1) * (l.factorial : ℝ) * (G ^ k' * (k'.factorial : ℝ))) :
    ‖∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1), AF i k' * BF (j - i) (k - k')‖ ≤
      (9 * G ^ 2) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
  have hterm : ∀ i ∈ Finset.range (j + 1), ∀ k' ∈ Finset.range (k + 1),
      ‖AF i k' * BF (j - i) (k - k')‖ ≤
        G ^ (j + k + 2) * (((i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
          ((k'.factorial : ℝ) * ((k - k').factorial : ℝ))) := by
    intro i hi k' hk'
    rw [Finset.mem_range] at hi hk'
    rw [norm_mul]
    have hpow : G ^ (j + k + 2) =
        G ^ (i + 1) * G ^ k' * (G ^ ((j - i) + 1) * G ^ (k - k')) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    calc ‖AF i k'‖ * ‖BF (j - i) (k - k')‖
        ≤ (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k' * (k'.factorial : ℝ))) *
            (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ) *
              (G ^ (k - k') * ((k - k').factorial : ℝ))) :=
          mul_le_mul (hA i k') (hB (j - i) (k - k')) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _))
              (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)))
      _ = G ^ (j + k + 2) * (((i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
            ((k'.factorial : ℝ) * ((k - k').factorial : ℝ))) := by
          rw [hpow]; ring
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), ‖∑ k' ∈ Finset.range (k + 1), AF i k' * BF (j - i) (k - k')‖
      ≤ ∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1), G ^ (j + k + 2) *
          (((i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
            ((k'.factorial : ℝ) * ((k - k').factorial : ℝ))) :=
        Finset.sum_le_sum fun i hi =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' hk' => hterm i hi k' hk')
    _ = G ^ (j + k + 2) * ((∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
          (∑ k' ∈ Finset.range (k + 1), (k'.factorial : ℝ) * ((k - k').factorial : ℝ))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ G ^ (j + k + 2) * ((3 * (j.factorial : ℝ)) * (3 * (k.factorial : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hG0 _)
        exact mul_le_mul (atomMul_fact_sum_le_real j) (atomMul_fact_sum_le_real k)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity)
    _ = 9 * G ^ (j + k + 2) * ((j.factorial : ℝ) * (k.factorial : ℝ)) := by ring
    _ ≤ (9 * G ^ 2) ^ (j + k + 1) * ((j.factorial : ℝ) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (atomMul_pow_le hGone (j + k)) (by positivity)
    _ = (9 * G ^ 2) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by ring

private theorem atomMul_analytic_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Set E) (N : Finset ι) (f : ι → E → ℂ)
    (h : ∀ i ∈ N, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun x => ∑ i ∈ N, f i x) s := by
  have := Finset.analyticOnNhd_sum (𝕜 := ℂ) N h
  convert this using 1
  ext x
  simp [Finset.sum_apply]

private theorem atomMul_embed_analytic {a m n : ℕ} (c : ComplexSpace m) (ρ : ℝ)
    (incl : Fin m → Fin n) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n =>
        (p.1, p.2.1, p.2.2.1, atomAff c ρ incl p.2.2.2)) Set.univ := by
  have h1 : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.1) Set.univ :=
    analyticOnNhd_fst
  have hsnd : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2) Set.univ :=
    analyticOnNhd_snd
  have h21 : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2.1) Set.univ :=
    analyticOnNhd_fst.comp hsnd (Set.mapsTo_univ _ _)
  have h22 : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2.2) Set.univ :=
    analyticOnNhd_snd.comp hsnd (Set.mapsTo_univ _ _)
  have h221 : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2.2.1) Set.univ :=
    analyticOnNhd_fst.comp h22 (Set.mapsTo_univ _ _)
  have h222 : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2.2.2) Set.univ :=
    analyticOnNhd_snd.comp h22 (Set.mapsTo_univ _ _)
  have haff : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => atomAff c ρ incl p.2.2.2)
      Set.univ :=
    (atomAff_analytic c ρ incl).comp h222 (Set.mapsTo_univ _ _)
  exact h1.prod (h21.prod (h221.prod haff))

private theorem atomMul_embedFormal_analytic {a m n : ℕ} (c : ComplexSpace m) (ρ : ℝ)
    (incl : Fin m → Fin n) :
    AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n =>
        (p.1, p.2.1, atomAff c ρ incl p.2.2)) Set.univ := by
  have h1 : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.1) Set.univ :=
    analyticOnNhd_fst
  have hsnd : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2) Set.univ :=
    analyticOnNhd_snd
  have h21 : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2.1) Set.univ :=
    analyticOnNhd_fst.comp hsnd (Set.mapsTo_univ _ _)
  have h22 : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => p.2.2) Set.univ :=
    analyticOnNhd_snd.comp hsnd (Set.mapsTo_univ _ _)
  have haff : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n => atomAff c ρ incl p.2.2) Set.univ :=
    (atomAff_analytic c ρ incl).comp h22 (Set.mapsTo_univ _ _)
  exact h1.prod (h21.prod haff)

private theorem atomMul_oneOuter_analytic {a m n : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (incl : Fin m → Fin n) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n =>
        O.outer j p.1 p.2.1 p.2.2.1 (atomAff O.center O.radius incl p.2.2.2))
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ
        Metric.ball (0 : ComplexSpace n) 1) := by
  refine (O.outer_analytic j).comp
      (AnalyticOnNhd.mono (atomMul_embed_analytic (a := a) O.center O.radius incl)
        (Set.subset_univ _)) ?_
  intro p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, atomAff_mem_ball O.radius_pos hp.2.2.2⟩

private theorem atomMul_oneFormal_analytic {a m n : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (incl : Fin m → Fin n)
    {F : ℝ} (hF : F ≤ O.formalRadius) (j k : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace n =>
        O.outerFormal j k p.1 p.2.1 (atomAff O.center O.radius incl p.2.2))
      (Metric.ball (0 : Fin 5 → ℂ) F ×ˢ room ×ˢ Metric.ball (0 : ComplexSpace n) 1) := by
  refine (O.outerFormal_analytic j k).comp
      (AnalyticOnNhd.mono (atomMul_embedFormal_analytic (a := a) O.center O.radius incl)
        (Set.subset_univ _)) ?_
  intro p hp
  exact ⟨Metric.ball_subset_ball hF hp.1, hp.2.1, atomAff_mem_ball O.radius_pos hp.2.2⟩

private theorem atomMul_outer_analytic {a m₁ m₂ : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O₁ : SlowChargeOuterSlots m₁ r θ₀ α₀ room upper)
    (O₂ : SlowChargeOuterSlots m₂ r θ₀ α₀ room upper) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace (m₁ + m₂) =>
        atomMulOuter O₁ O₂ j p.1 p.2.1 p.2.2.1 p.2.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ
        Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1) := by
  unfold atomMulOuter
  refine atomMul_analytic_sum
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ
        Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1)
      (Finset.range (j + 1))
      (fun i (p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace (m₁ + m₂)) =>
        O₁.outer i p.1 p.2.1 p.2.2.1 (atomAff O₁.center O₁.radius (Fin.castAdd m₂) p.2.2.2) *
          O₂.outer (j - i) p.1 p.2.1 p.2.2.1
            (atomAff O₂.center O₂.radius (Fin.natAdd m₁) p.2.2.2))
      (fun i _ => ?_)
  exact (atomMul_oneOuter_analytic O₁ (Fin.castAdd m₂) i).mul
    (atomMul_oneOuter_analytic O₂ (Fin.natAdd m₁) (j - i))

private theorem atomMul_outerFormal_analytic {a m₁ m₂ : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (O₁ : SlowChargeOuterSlots m₁ r θ₀ α₀ room upper)
    (O₂ : SlowChargeOuterSlots m₂ r θ₀ α₀ room upper) (j k : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace (m₁ + m₂) =>
        atomMulFormal O₁ O₂ j k p.1 p.2.1 p.2.2)
      (Metric.ball (0 : Fin 5 → ℂ) (min O₁.formalRadius O₂.formalRadius) ×ˢ room ×ˢ
        Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1) := by
  unfold atomMulFormal
  refine atomMul_analytic_sum
      (Metric.ball (0 : Fin 5 → ℂ) (min O₁.formalRadius O₂.formalRadius) ×ˢ room ×ˢ
        Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1)
      (Finset.range (j + 1))
      (fun i (p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace (m₁ + m₂)) =>
        ∑ k' ∈ Finset.range (k + 1),
          O₁.outerFormal i k' p.1 p.2.1 (atomAff O₁.center O₁.radius (Fin.castAdd m₂) p.2.2) *
            O₂.outerFormal (j - i) (k - k') p.1 p.2.1
              (atomAff O₂.center O₂.radius (Fin.natAdd m₁) p.2.2))
      (fun i _ => ?_)
  refine atomMul_analytic_sum
      (Metric.ball (0 : Fin 5 → ℂ) (min O₁.formalRadius O₂.formalRadius) ×ˢ room ×ˢ
        Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1)
      (Finset.range (k + 1))
      (fun k' (p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace (m₁ + m₂)) =>
        O₁.outerFormal i k' p.1 p.2.1 (atomAff O₁.center O₁.radius (Fin.castAdd m₂) p.2.2) *
          O₂.outerFormal (j - i) (k - k') p.1 p.2.1
            (atomAff O₂.center O₂.radius (Fin.natAdd m₁) p.2.2))
      (fun k' _ => ?_)
  exact (atomMul_oneFormal_analytic O₁ (Fin.castAdd m₂) (min_le_left _ _) i k').mul
    (atomMul_oneFormal_analytic O₂ (Fin.natAdd m₁) (min_le_right _ _) (j - i) (k - k'))

private theorem atomMul_slots_outer_bound {a m₁ m₂ : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O₁ : SlowChargeOuterSlots m₁ r θ₀ α₀ room upper)
    (O₂ : SlowChargeOuterSlots m₂ r θ₀ α₀ room upper) {G : ℝ} (hGone : 1 ≤ G) (hG0 : 0 ≤ G)
    (hG1 : O₁.gevrey ≤ G) (hG2 : O₂.gevrey ≤ G) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (u : ComplexSpace (m₁ + m₂)) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    (hu : u ∈ Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1) :
    ‖atomMulOuter O₁ O₂ j q ζ w u‖ ≤ (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
  unfold atomMulOuter
  have huL : atomAff O₁.center O₁.radius (Fin.castAdd m₂) u ∈ Metric.ball O₁.center O₁.radius :=
    atomAff_mem_ball O₁.radius_pos hu
  have huR : atomAff O₂.center O₂.radius (Fin.natAdd m₁) u ∈ Metric.ball O₂.center O₂.radius :=
    atomAff_mem_ball O₂.radius_pos hu
  exact atomMul_cauchy_bound hGone hG0
    (fun i => O₁.outer i q ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m₂) u))
    (fun l => O₂.outer l q ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m₁) u)) j
    (fun i => atomMul_outer_coeff O₁ hG1 hq hζ hw huL i)
    (fun l => atomMul_outer_coeff O₂ hG2 hq hζ hw huR l)

private theorem atomMul_slots_formal_bound {a m₁ m₂ : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (O₁ : SlowChargeOuterSlots m₁ r θ₀ α₀ room upper)
    (O₂ : SlowChargeOuterSlots m₂ r θ₀ α₀ room upper) {G : ℝ} (hGone : 1 ≤ G) (hG0 : 0 ≤ G)
    (hG1 : O₁.gevrey ≤ G) (hG2 : O₂.gevrey ≤ G) (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (u : ComplexSpace (m₁ + m₂))
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (min O₁.formalRadius O₂.formalRadius)) (hw : w ∈ room)
    (hu : u ∈ Metric.ball (0 : ComplexSpace (m₁ + m₂)) 1) :
    ‖atomMulFormal O₁ O₂ j k ζ w u‖ ≤
      (9 * G ^ 2) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
  unfold atomMulFormal
  have hζ1 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₁.formalRadius :=
    Metric.ball_subset_ball (min_le_left _ _) hζ
  have hζ2 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₂.formalRadius :=
    Metric.ball_subset_ball (min_le_right _ _) hζ
  have huL : atomAff O₁.center O₁.radius (Fin.castAdd m₂) u ∈ Metric.ball O₁.center O₁.radius :=
    atomAff_mem_ball O₁.radius_pos hu
  have huR : atomAff O₂.center O₂.radius (Fin.natAdd m₁) u ∈ Metric.ball O₂.center O₂.radius :=
    atomAff_mem_ball O₂.radius_pos hu
  exact atomMul_formal_bound hGone hG0
    (fun i k' => O₁.outerFormal i k' ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m₂) u))
    (fun l k' => O₂.outerFormal l k' ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m₁) u)) j k
    (fun i k' => atomMul_formal_coeff O₁ hG1 hζ1 hw huL i k')
    (fun l k' => atomMul_formal_coeff O₂ hG2 hζ2 hw huR l k')

/-- Replace `G^(j+2)` by the product Gevrey growth `(9 G^2)^(j+1)`. -/
private theorem atomMul_gevrey_upgrade {G C fact m qn : ℝ} {j : ℕ} (hGone : 1 ≤ G) (hG0 : 0 ≤ G)
    (hC : 0 ≤ C) (hfact : 0 ≤ fact) :
    C * (G ^ (j + 2) * fact) * Real.exp (-(m * qn)) ≤
      C * (9 * G ^ 2) ^ (j + 1) * fact * Real.exp (-(m * qn)) := by
  have hpow : G ^ (j + 2) ≤ (9 * G ^ 2) ^ (j + 1) := by
    have h9 := atomMul_pow_le hGone j
    linarith [pow_nonneg hG0 (j + 2)]
  have hE0 : 0 ≤ Real.exp (-(m * qn)) := (Real.exp_pos _).le
  calc C * (G ^ (j + 2) * fact) * Real.exp (-(m * qn))
      ≤ C * ((9 * G ^ 2) ^ (j + 1) * fact) * Real.exp (-(m * qn)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hfact) hC) hE0
    _ = C * (9 * G ^ 2) ^ (j + 1) * fact * Real.exp (-(m * qn)) := by ring

private theorem atomMul_chargePower_add {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) (j₁ j₂ : ℤ) :
    AdditiveA.chargePower d (j₁ + j₂) z =
      AdditiveA.chargePower d j₁ z * AdditiveA.chargePower d j₂ z := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold AdditiveA.chargePower
  have hexp : ((j₁ + j₂ : ℤ) : ℂ) / (d : ℂ) = (j₁ : ℂ) / (d : ℂ) + (j₂ : ℂ) / (d : ℂ) := by
    push_cast
    exact add_div _ _ _
  rw [hexp, Complex.cpow_add _ _ hz]

private theorem atomMul_chargePrefactor_add {d : ℕ} (hd : 0 < d) (π₁ π₂ : ℤ × ℤ × ℕ × ℕ)
    {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargePrefactor d (π₁ + π₂) q Q = chargePrefactor d π₁ q Q * chargePrefactor d π₂ q Q := by
  unfold chargePrefactor
  have hα : AdditiveA.chargePower d (π₁ + π₂).1 q =
      AdditiveA.chargePower d π₁.1 q * AdditiveA.chargePower d π₂.1 q := by
    rw [Prod.fst_add]
    exact atomMul_chargePower_add hd hq _ _
  have hβ : AdditiveA.chargePower d (π₁ + π₂).2.1 Q =
      AdditiveA.chargePower d π₁.2.1 Q * AdditiveA.chargePower d π₂.2.1 Q := by
    rw [Prod.snd_add, Prod.fst_add]
    exact atomMul_chargePower_add hd hQ _ _
  have he : Complex.log q ^ (π₁ + π₂).2.2.1 =
      Complex.log q ^ π₁.2.2.1 * Complex.log q ^ π₂.2.2.1 := by
    rw [Prod.snd_add, Prod.snd_add, Prod.fst_add, pow_add]
  have hf : Complex.log Q ^ (π₁ + π₂).2.2.2 =
      Complex.log Q ^ π₁.2.2.2 * Complex.log Q ^ π₂.2.2.2 := by
    rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, pow_add]
  rw [hα, hβ, he, hf]
  ring

private theorem atomMul_wide_inner {θ s α : ℝ} {upper : Bool} {q Q : ℂ}
    (hQ : (q, Q) ∈ Hilbert16.AdditiveA.additiveWideClockRoom θ s α upper) :
    q ∈ additiveInnerRoom θ α upper := by
  simp only [Hilbert16.AdditiveA.additiveWideClockRoom, additiveInnerRoom, Set.mem_setOf_eq] at hQ ⊢
  exact ⟨hQ.1, hQ.2.2.2.1⟩

private theorem atomMul_args_ball {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) {upper : Bool} {q Q : ℂ}
    (hQ : (q, Q) ∈ Hilbert16.AdditiveA.additiveWideClockRoom θ₀ s₀ α₀ upper) :
    chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := by
  obtain ⟨hball, _⟩ := Hilbert16.AdditiveA.chargeArguments_wide hd hθ₀ upper hQ (R := 0)
    (by positivity)
  exact Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hr zero_le_two) hball

/-- The product of two atom values is the value of an atom (for nonzero clocks).
Proof sketch: normalize both atoms to center `0` and radius `1`: slots of `A_i` are replaced by `v ↦ c_i + ρ_i v` in the outer series and
the inner factors by `(inner - c_i)/ρ_i` (`SlowChargeInner.exists_affine`, with `inner_mem` becoming `≤ 1/2`); then `slots := m₁ + m₂`
(`Fin.append` of slot vectors and inner factors, `Fin.addCases`), `prefactor := π₁ + π₂`, `outer j v := ∑_{i ≤ j} O₁ i (c₁ + ρ₁ v_L) · O₂ (j-i) (c₂ + ρ₂ v_R)`,
`outerFormal j k` the double Cauchy product, `formalRadius := min`, `gevrey := 9 (max g₁ g₂)^2` (`∑_{i≤j} i! (j-i)! ≤ 3 j!`), `outer_formal` as in
`AdditiveA.SlowChargeOuter.exists_mul_link` (OuterProduct.lean, proved), `outerActual v := g₁ (c₁ + ρ₁ v_L) g₂ (c₂ + ρ₂ v_R)`, link as there
(both truncated sums bounded by `2 g_i` for `p ≤ 1/(2 g_i)` by `outer_bound` at `ζ = chargeArguments d q Q`, which lies in `ball 0 (2r)` on the wide
room by `AdditiveA.chargeArguments_wide` and `hr`; the actual quantities bounded via their links). `chargePrefactor d (π₁ + π₂) q Q =
chargePrefactor d π₁ q Q · chargePrefactor d π₂ q Q` for `q, Q ≠ 0` (`Complex.cpow_add`, `pow_add`). Source: `06-additive.tex:1162–1196`. -/
theorem SlowChargeAtom.exists_mul {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) (A₁ A₂ : SlowChargeAtom d r θ₀ s₀ α₀ room upper) :
    ∃ A : SlowChargeAtom d r θ₀ s₀ α₀ room upper, ∀ R q Q w, q ≠ 0 → Q ≠ 0 →
      A.value R q Q w = A₁.value R q Q w * A₂.value R q Q w := by

  classical
  let O₁ := A₁.term.outer
  let O₂ := A₂.term.outer
  let m1 := A₁.term.slots
  let m2 := A₂.term.slots
  let c1 := O₁.center
  let c2 := O₂.center
  let ρ1 := O₁.radius
  let ρ2 := O₂.radius
  set G : ℝ := max O₁.gevrey O₂.gevrey with hGdef
  have hG1 : O₁.gevrey ≤ G := le_max_left _ _
  have hG2 : O₂.gevrey ≤ G := le_max_right _ _
  have hGone : 1 ≤ G := le_trans O₁.one_le_gevrey hG1
  have hG0 : 0 ≤ G := by linarith
  have hGne : G ≠ 0 := ne_of_gt (by linarith)
  have hEx1 (i : Fin m1) :=
    SlowChargeInner.exists_affine hθ₀ (A₁.term.inner i) (A₁.inner_link i) (c1 i) (ρ1⁻¹ : ℂ)
  have hEx2 (i : Fin m2) :=
    SlowChargeInner.exists_affine hθ₀ (A₂.term.inner i) (A₂.inner_link i) (c2 i) (ρ2⁻¹ : ℂ)
  let I1 : Fin m1 → SlowChargeInner d r θ₀ α₀ room upper := fun i => Classical.choose (hEx1 i)
  let I2 : Fin m2 → SlowChargeInner d r θ₀ α₀ room upper := fun i => Classical.choose (hEx2 i)
  have hI1 := fun i => Classical.choose_spec (hEx1 i)
  have hI2 := fun i => Classical.choose_spec (hEx2 i)
  let fAct1 : Fin m1 → ℝ → ℂ → ℂ → ComplexSpace a → ℂ :=
    fun i R q Q w => (ρ1⁻¹ : ℂ) * (A₁.innerActual i R q Q w - c1 i)
  let fAct2 : Fin m2 → ℝ → ℂ → ℂ → ComplexSpace a → ℂ :=
    fun i R q Q w => (ρ2⁻¹ : ℂ) * (A₂.innerActual i R q Q w - c2 i)
  have hOF : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace (m1 + m2)),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        u ∈ Metric.ball (0 : ComplexSpace (m1 + m2)) 1 →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖atomMulOuter O₁ O₂ j q ζ w u -
              ∑ k ∈ Finset.range J, atomMulFormal O₁ O₂ j k ζ w u * q⁻¹ ^ k‖ ≤
            constant * (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) *
              Real.exp (-(decay * ‖q‖)) := by
    obtain ⟨PA, hPA, HA⟩ := O₁.outer_formal
    obtain ⟨PB, hPB, HB⟩ := O₂.outer_formal
    have hGpos : 0 < 1 / (8 * G) := div_pos one_pos (by linarith)
    set P : ℝ := min (min PA PB) (1 / (8 * G)) with hPdef
    have hP : 0 < P := lt_min (lt_min hPA hPB) hGpos
    have hPG : P * G ≤ 1 / 8 := by
      have h1 : P ≤ 1 / (8 * G) := min_le_right _ _
      calc P * G ≤ 1 / (8 * G) * G := mul_le_mul_of_nonneg_right h1 hG0
        _ = 1 / 8 := by field_simp [hGne]
    have hPA' : P ≤ PA := (min_le_left _ _).trans (min_le_left _ _)
    have hPB' : P ≤ PB := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨P, hP, fun p hp hpP => ?_⟩
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := HA p hp (hpP.trans hPA')
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := HB p hp (hpP.trans hPB')
    have hpG : p * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hpP hG0).trans hPG
    have hm0 : 0 < min (min d₁ d₂) (Real.log 2 * p / 2) :=
      lt_min (lt_min hd₁ hd₂) (div_pos (mul_pos (Real.log_pos (by norm_num)) hp) two_pos)
    refine ⟨min (min d₁ d₂) (Real.log 2 * p / 2), 3 * (C₁ + 2 * C₂ + 2), hm0, by linarith,
      fun j q ζ w u hq hζ hw hu J hJ₁ hJ₂ => ?_⟩
    have huL : atomAff O₁.center O₁.radius (Fin.castAdd m2) u ∈ Metric.ball O₁.center O₁.radius :=
      atomAff_mem_ball O₁.radius_pos hu
    have huR : atomAff O₂.center O₂.radius (Fin.natAdd m1) u ∈ Metric.ball O₂.center O₂.radius :=
      atomAff_mem_ball O₂.radius_pos hu
    have hζ1 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₁.formalRadius :=
      atomMul_ball_mem O₁.formalRadius_gt hζ
    have hζ2 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₂.formalRadius :=
      atomMul_ball_mem O₂.formalRadius_gt hζ
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (atomMul_inner_ne_zero hq)
    let A : ℕ → ℂ := fun i =>
      O₁.outer i q ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m2) u)
    let B : ℕ → ℂ := fun l =>
      O₂.outer l q ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m1) u)
    let AF : ℕ → ℕ → ℂ := fun i k =>
      O₁.outerFormal i k ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m2) u)
    let BF : ℕ → ℕ → ℂ := fun l k =>
      O₂.outerFormal l k ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m1) u)
    have hRawA : ∀ i, ‖A i - ∑ k ∈ Finset.range J, AF i k * q⁻¹ ^ k‖ ≤
        C₁ * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)) := by
      intro i
      refine (hb₁ i q ζ w (atomAff O₁.center O₁.radius (Fin.castAdd m2) u) hq hζ hw huL J hJ₁
        hJ₂).trans ?_
      have hbase := pow_le_pow_left₀ (le_trans zero_le_one O₁.one_le_gevrey) hG1 (i + 1)
      have h := mul_le_mul_of_nonneg_left hbase hC₁.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have hRawB : ∀ l, ‖B l - ∑ k ∈ Finset.range J, BF l k * q⁻¹ ^ k‖ ≤
        C₂ * G ^ (l + 1) * (l.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)) := by
      intro l
      refine (hb₂ l q ζ w (atomAff O₂.center O₂.radius (Fin.natAdd m1) u) hq hζ hw huR J hJ₁
        hJ₂).trans ?_
      have hbase := pow_le_pow_left₀ (le_trans zero_le_one O₂.one_le_gevrey) hG2 (l + 1)
      have h := mul_le_mul_of_nonneg_left hbase hC₂.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have hBn : ∀ l, ‖B l‖ ≤ G ^ (l + 1) * (l.factorial : ℝ) := fun l =>
      atomMul_outer_coeff O₂ hG2 hq hζ hw huR l
    have hA'n : ∀ i k, ‖AF i k‖ ≤
        G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := fun i k =>
      atomMul_formal_coeff O₁ hG1 hζ1 hw huL i k
    have hB'n : ∀ l k, ‖BF l k‖ ≤
        G ^ (l + 1) * (l.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := fun l k =>
      atomMul_formal_coeff O₂ hG2 hζ2 hw huR l k
    have hpt := atomMul_formal_pointwise hGone hp hpG hC₁.le hC₂.le hd₁ hd₂ A B AF BF j q J hq0
      hJ₁ hJ₂ hBn hA'n hB'n hRawA hRawB
    refine hpt.trans ?_
    exact atomMul_gevrey_upgrade hGone hG0 (by linarith) (Nat.cast_nonneg _)
  let outerS : SlowChargeOuterSlots (m1 + m2) r θ₀ α₀ room upper :=
    { center := 0
      radius := 1
      radius_pos := zero_lt_one
      outer := atomMulOuter O₁ O₂
      outerFormal := atomMulFormal O₁ O₂
      formalRadius := min O₁.formalRadius O₂.formalRadius
      formalRadius_gt := lt_min O₁.formalRadius_gt O₂.formalRadius_gt
      gevrey := 9 * G ^ 2
      one_le_gevrey := by
        have hsq : (1 : ℝ) ≤ G ^ 2 := by
          rw [pow_two]
          simpa using mul_le_mul hGone hGone zero_le_one hG0
        exact hsq.trans (le_mul_of_one_le_left (pow_nonneg hG0 2) (by norm_num : (1 : ℝ) ≤ 9))
      outer_analytic := atomMul_outer_analytic O₁ O₂
      outer_bound := fun j q ζ w u hq hζ hw hu =>
        atomMul_slots_outer_bound O₁ O₂ hGone hG0 hG1 hG2 j q ζ w u hq hζ hw hu
      outerFormal_analytic := atomMul_outerFormal_analytic O₁ O₂
      outerFormal_bound := fun j k ζ w u hζ hw hu =>
        atomMul_slots_formal_bound O₁ O₂ hGone hG0 hG1 hG2 j k ζ w u hζ hw hu
      outer_formal := hOF }
  let termS : SlowChargeTerm d r θ₀ α₀ room upper :=
    { prefactor := A₁.term.prefactor + A₂.term.prefactor
      slots := m1 + m2
      outer := outerS
      inner := Fin.append I1 I2
      formalRadius_le := by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left I1 I2 j]
          calc outerS.formalRadius ≤ O₁.formalRadius := min_le_left _ _
            _ ≤ (A₁.term.inner j).formalRadius := A₁.term.formalRadius_le j
            _ = (I1 j).formalRadius := (hI1 j).2.1.symm
        · intro k
          rw [Fin.append_right I1 I2 k]
          calc outerS.formalRadius ≤ O₂.formalRadius := min_le_right _ _
            _ ≤ (A₂.term.inner k).formalRadius := A₂.term.formalRadius_le k
            _ = (I2 k).formalRadius := (hI2 k).2.1.symm
      inner_mem := by
        intro i R q z w hq hqR hz hw hzR
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left I1 I2 j, (hI1 j).1 R q z w]
          have hc0 : outerS.center (Fin.castAdd m2 j) = 0 := rfl
          rw [hc0, sub_zero]
          exact atomMul_half_scale O₁.radius_pos
            (A₁.term.inner_mem j R q z w hq hqR hz hw hzR)
        · intro k
          rw [Fin.append_right I1 I2 k, (hI2 k).1 R q z w]
          have hc0 : outerS.center (Fin.natAdd m1 k) = 0 := rfl
          rw [hc0, sub_zero]
          exact atomMul_half_scale O₂.radius_pos
            (A₂.term.inner_mem k R q z w hq hqR hz hw hzR)
      formal_mem := by
        intro i z w hz hw
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left I1 I2 j, (hI1 j).2.2.1 z w]
          have hc0 : outerS.center (Fin.castAdd m2 j) = 0 := rfl
          rw [hc0, sub_zero]
          exact atomMul_half_scale O₁.radius_pos
            (A₁.term.formal_mem j z w (lt_of_lt_of_le hz (min_le_left _ _)) hw)
        · intro k
          rw [Fin.append_right I1 I2 k, (hI2 k).2.2.1 z w]
          have hc0 : outerS.center (Fin.natAdd m1 k) = 0 := rfl
          rw [hc0, sub_zero]
          exact atomMul_half_scale O₂.radius_pos
            (A₂.term.formal_mem k z w (lt_of_lt_of_le hz (min_le_right _ _)) hw)
      infinite_mem := by
        intro i q w hq hw
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left I1 I2 j, (hI1 j).2.2.2.1 q w]
          have hc0 : outerS.center (Fin.castAdd m2 j) = 0 := rfl
          rw [hc0, sub_zero]
          exact atomMul_half_scale O₁.radius_pos (A₁.term.infinite_mem j q w hq hw)
        · intro k
          rw [Fin.append_right I1 I2 k, (hI2 k).2.2.2.1 q w]
          have hc0 : outerS.center (Fin.natAdd m1 k) = 0 := rfl
          rw [hc0, sub_zero]
          exact atomMul_half_scale O₂.radius_pos (A₂.term.infinite_mem k q w hq hw) }
  let atom : SlowChargeAtom d r θ₀ s₀ α₀ room upper := {
    term := termS
    outerActual := fun R q Q w (v : ComplexSpace (m1 + m2)) =>
      A₁.outerActual R q Q w (atomAff c1 ρ1 (Fin.castAdd m2) v) *
        A₂.outerActual R q Q w (atomAff c2 ρ2 (Fin.natAdd m1) v)
    innerActual := Fin.append fAct1 fAct2
    outer_link := by
              obtain ⟨P₁, hP₁, H₁⟩ := A₁.outer_link
              obtain ⟨P₂, hP₂, H₂⟩ := A₂.outer_link
              have hGpos : 0 < 1 / (8 * G) := div_pos one_pos (by linarith)
              set P : ℝ := min (min P₁ P₂) (1 / (8 * G)) with hPdef
              have hPpos : 0 < P := lt_min (lt_min hP₁ hP₂) hGpos
              have hPG : P * G ≤ 1 / 8 := by
                have h1 : P ≤ 1 / (8 * G) := min_le_right _ _
                calc P * G ≤ 1 / (8 * G) * G := mul_le_mul_of_nonneg_right h1 hG0
                  _ = 1 / 8 := by field_simp [hGne]
              have hP₁' : P ≤ P₁ := (min_le_left _ _).trans (min_le_left _ _)
              have hP₂' : P ≤ P₂ := (min_le_left _ _).trans (min_le_right _ _)
              refine ⟨P, hPpos, fun p hp hpP => ?_⟩
              obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hL₁⟩ := H₁ p hp (hpP.trans hP₁')
              obtain ⟨T₂, d₂, C₂, hd₂, hC₂, hL₂⟩ := H₂ p hp (hpP.trans hP₂')
              have hpG : p * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hpP hG0).trans hPG
              have hm0 : 0 < min (min d₁ d₂) (Real.log 2 * p / 2) :=
                lt_min (lt_min hd₁ hd₂) (div_pos (mul_pos (Real.log_pos (by norm_num)) hp) two_pos)
              have hK : 0 < C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2 := by
                have h1 : 0 < C₁ * (2 * G + C₂) := mul_pos hC₁ (by linarith)
                have h2 : 0 ≤ 2 * G * C₂ := mul_nonneg (by linarith) hC₂.le
                have h3 : 0 < 2 * G ^ 2 := mul_pos two_pos (pow_pos (by linarith) 2)
                linarith
              refine ⟨max T₁ T₂, min (min d₁ d₂) (Real.log 2 * p / 2),
                C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2, hm0, hK,
                fun q Q hQ hT w hw R hR₁ hR₂ hR₃ v hv J hJ₁ hJ₂ => ?_⟩
              have huL : atomAff c1 ρ1 (Fin.castAdd m2) v ∈ Metric.ball c1 ρ1 :=
                atomAff_mem_ball O₁.radius_pos hv
              have huR : atomAff c2 ρ2 (Fin.natAdd m1) v ∈ Metric.ball c2 ρ2 :=
                atomAff_mem_ball O₂.radius_pos hv
              have hζ := atomMul_args_ball hd hr hθ₀ hQ
              have hqI := atomMul_wide_inner hQ
              have hwide := hQ
              simp only [Hilbert16.AdditiveA.additiveWideClockRoom, Set.mem_setOf_eq] at hwide
              have hQpos : 0 < ‖Q‖ := by linarith [hwide.2.1, norm_nonneg q]
              let uL : ComplexSpace m1 := atomAff c1 ρ1 (Fin.castAdd m2) v
              let uR : ComplexSpace m2 := atomAff c2 ρ2 (Fin.natAdd m1) v
              let ζ : Fin 5 → ℂ := chargeArguments d q Q
              have hAn : ∀ s, ‖O₁.outer s q ζ w uL‖ ≤ G * (G ^ s * (s.factorial : ℝ)) := fun s =>
                (atomMul_outer_coeff O₁ hG1 hqI hζ hw huL s).trans (le_of_eq (by ring))
              have hBn : ∀ t, ‖O₂.outer t q ζ w uR‖ ≤ G * (G ^ t * (t.factorial : ℝ)) := fun t =>
                (atomMul_outer_coeff O₂ hG2 hqI hζ hw huR t).trans (le_of_eq (by ring))
              have hT1 : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
              have hT2 : T₂ < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
              have hf₁ : ‖A₁.outerActual R q Q w uL -
                  ∑ s ∈ Finset.range J, O₁.outer s q ζ w uL * Q⁻¹ ^ s‖ ≤
                  C₁ * Real.exp (-(d₁ * ‖Q‖)) :=
                hL₁ q Q hQ hT1 w hw R hR₁ hR₂ hR₃ uL huL J hJ₁ hJ₂
              have hf₂ : ‖A₂.outerActual R q Q w uR -
                  ∑ s ∈ Finset.range J, O₂.outer s q ζ w uR * Q⁻¹ ^ s‖ ≤
                  C₂ * Real.exp (-(d₂ * ‖Q‖)) :=
                hL₂ q Q hQ hT2 w hw R hR₁ hR₂ hR₃ uR huR J hJ₁ hJ₂
              have hpt := atomMul_link_pointwise hGone hp hpG hC₁.le hC₂.le hd₁ hd₂
                (A₁.outerActual R q Q w uL) (A₂.outerActual R q Q w uR)
                (fun s => O₁.outer s q ζ w uL) (fun t => O₂.outer t q ζ w uR) Q J hQpos hJ₁ hJ₂
                hAn hBn hf₁ hf₂
              simpa [atomMulOuter, termS, outerS, uL, uR, ζ] using hpt
    inner_link := by
              intro i
              refine Fin.addCases ?_ ?_ i
              · intro j
                change SlowChargeInnerLink s₀ (Fin.append I1 I2 (Fin.castAdd m2 j))
                  (Fin.append fAct1 fAct2 (Fin.castAdd m2 j))
                rw [Fin.append_left I1 I2 j, Fin.append_left fAct1 fAct2 j]
                exact (hI1 j).2.2.2.2
              · intro k
                change SlowChargeInnerLink s₀ (Fin.append I1 I2 (Fin.natAdd m1 k))
                  (Fin.append fAct1 fAct2 (Fin.natAdd m1 k))
                rw [Fin.append_right I1 I2 k, Fin.append_right fAct1 fAct2 k]
                exact (hI2 k).2.2.2.2 }
  refine ⟨atom, ?_⟩
  intro R q Q w hq0 hQ0
  have hfun1 : ∀ j, atom.innerActual (Fin.castAdd m2 j) = fAct1 j := fun j => by
    change Fin.append fAct1 fAct2 (Fin.castAdd m2 j) = fAct1 j
    exact Fin.append_left fAct1 fAct2 j
  have hfun2 : ∀ k, atom.innerActual (Fin.natAdd m1 k) = fAct2 k := fun k => by
    change Fin.append fAct1 fAct2 (Fin.natAdd m1 k) = fAct2 k
    exact Fin.append_right fAct1 fAct2 k
  have hback1 :
      atomAff c1 ρ1 (Fin.castAdd m2) (fun i => atom.innerActual i R q Q w) =
        fun j => A₁.innerActual j R q Q w := by
    funext j
    rw [atomAff]
    have happ := congr_fun (congr_fun (congr_fun (congr_fun (hfun1 j) R) q) Q) w
    have hf : fAct1 j R q Q w = (ρ1⁻¹ : ℂ) * (A₁.innerActual j R q Q w - c1 j) := rfl
    rw [happ, hf]
    exact atomMul_affine_cancel O₁.radius_pos.ne' (c1 j) (A₁.innerActual j R q Q w)
  have hback2 :
      atomAff c2 ρ2 (Fin.natAdd m1) (fun i => atom.innerActual i R q Q w) =
        fun k => A₂.innerActual k R q Q w := by
    funext k
    rw [atomAff]
    have happ := congr_fun (congr_fun (congr_fun (congr_fun (hfun2 k) R) q) Q) w
    have hf : fAct2 k R q Q w = (ρ2⁻¹ : ℂ) * (A₂.innerActual k R q Q w - c2 k) := rfl
    rw [happ, hf]
    exact atomMul_affine_cancel O₂.radius_pos.ne' (c2 k) (A₂.innerActual k R q Q w)
  have hOA :
      atom.outerActual R q Q w (fun i => atom.innerActual i R q Q w) =
        A₁.outerActual R q Q w (fun j => A₁.innerActual j R q Q w) *
          A₂.outerActual R q Q w (fun k => A₂.innerActual k R q Q w) := by
    dsimp [atom]
    rw [hback1, hback2]
  have hpref : atom.term.prefactor = A₁.term.prefactor + A₂.term.prefactor := rfl
  rw [SlowChargeAtom.value, SlowChargeAtom.value, SlowChargeAtom.value, hOA, hpref,
    atomMul_chargePrefactor_add hd A₁.term.prefactor A₂.term.prefactor hq0 hQ0]
  ring

end Hilbert16.AdditiveB
