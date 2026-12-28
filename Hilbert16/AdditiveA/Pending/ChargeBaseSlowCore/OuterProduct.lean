import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # Products of outer series -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Factorial inequality `(d+1)! (c+1)! ≤ (d+c+1)!`. -/
private theorem outerProd_fact_mul_le (d c : ℕ) :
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
private theorem outerProd_fact_sum_le (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), i.factorial * (j - i).factorial ≤ 3 * j.factorial := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hmid : ∀ i ∈ Finset.range n,
      (i + 1).factorial * (n + 1 - (i + 1)).factorial ≤ n.factorial := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h := outerProd_fact_mul_le i (n - i - 1)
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
private theorem outerProd_fact_sum_le_real (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) * ((j - i).factorial : ℝ) ≤
      3 * (j.factorial : ℝ) := by
  exact_mod_cast outerProd_fact_sum_le j

/-- Truncated Cauchy identity: the sum over the anti-diagonals `i + l = k < J` equals the sum over
`i < J`, `l < J - i`. -/
private theorem outerProd_trunc (J : ℕ) (F : ℕ → ℕ → ℂ) :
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
private theorem outerProd_mul (J : ℕ) (A B : ℕ → ℂ) (x : ℂ) :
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
  have h3 := outerProd_trunc J (fun s t => A s * B t * x ^ (s + t))
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  congr 1
  rw [← h3]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.add_sub_of_le (by omega)]

/-- `J * J ≤ 2 * 2 ^ J`. -/
private theorem outerProd_sq_le (J : ℕ) : (J : ℝ) * J ≤ 2 * 2 ^ J := by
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
private theorem outerProd_quarter_le (J : ℕ) :
    (J : ℝ) * J * (1 / 4) ^ J ≤ 2 * (1 / 2) ^ J := by
  have h := outerProd_sq_le J
  have e : (2 : ℝ) ^ J * (1 / 4) ^ J = (1 / 2) ^ J := by
    rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
  calc (J : ℝ) * J * (1 / 4) ^ J ≤ 2 * 2 ^ J * (1 / 4) ^ J := mul_le_mul_of_nonneg_right h h4
    _ = 2 * (2 ^ J * (1 / 4) ^ J) := by ring
    _ = 2 * (1 / 2) ^ J := by rw [e]

/-- Half power bounded by a decaying exponential. -/
private theorem outerProd_half_pow_le (J : ℕ) {x : ℝ} (hx : x ≤ 2 * J) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2 / 2 * x)) := by
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [← hexp, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hx hl.le]

/-- A single scalar estimate for a cross term of degree at least `J`. -/
private theorem outerProd_scalar (J s t : ℕ) (hs : s < J) (ht : t < J) (hJ : J ≤ s + t)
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
private theorem outerProd_cross (J : ℕ) {G p : ℝ} (hG : 0 ≤ G) (hp : p * G ≤ 1 / 8)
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
      have hsc := outerProd_scalar J s t hs ht.2 (by omega) hG (norm_nonneg x) hp hx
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
private theorem outerProd_sum_le (J : ℕ) {G p y : ℝ} (hG : 0 ≤ G) (hp : p * G ≤ 1 / 8)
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
private theorem outerProd_pow_le {G : ℝ} (hG : 1 ≤ G) (n : ℕ) :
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
private theorem outerProd_inner_ne_zero {θ α : ℝ} {upper : Bool} {q : ℂ}
    (hq : q ∈ additiveInnerRoom θ α upper) : q ≠ 0 := by
  rintro rfl
  simp only [additiveInnerRoom, Set.mem_setOf_eq] at hq
  have h := hq.2
  cases upper <;> simp at h

/-- A ball of radius `2 r` lies in a ball of any radius `F` with `4 r < F`. -/
private theorem outerProd_ball_mem {r F : ℝ} (hF : 4 * r < F) {ζ : Fin 5 → ℂ}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r)) : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) F := by
  rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
  linarith [norm_nonneg ζ]

/-- Bound of an outer coefficient by its Gevrey growth. -/
private theorem outerProd_outer_norm {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuter r θ₀ α₀ room upper) {G : ℝ} (hG : O.gevrey ≤ G)
    {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a} (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room) (i : ℕ) :
    ‖O.outer i q ζ w‖ ≤ G ^ (i + 1) * (i.factorial : ℝ) := by
  have hgev0 : 0 ≤ O.gevrey := le_trans zero_le_one O.one_le_gevrey
  exact (O.outer_bound i q ζ w hq hζ hw).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgev0 hG _) (Nat.cast_nonneg _))

/-- Bound of a `q⁻¹` coefficient of an outer series by the product of Gevrey growths. -/
private theorem outerProd_formal_norm {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuter r θ₀ α₀ room upper) {G : ℝ} (hG : O.gevrey ≤ G)
    {ζ : Fin 5 → ℂ} {w : ComplexSpace a} (hζ : ζ ∈ Metric.ball 0 O.formalRadius)
    (hw : w ∈ room) (i k : ℕ) :
    ‖O.outerFormal i k ζ w‖ ≤ G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := by
  have hgev0 : 0 ≤ O.gevrey := le_trans zero_le_one O.one_le_gevrey
  have h := O.outerFormal_bound i k ζ w hζ hw
  calc ‖O.outerFormal i k ζ w‖ ≤ O.gevrey ^ (i + k + 1) * (i.factorial : ℝ) * (k.factorial : ℝ) := h
    _ ≤ G ^ (i + k + 1) * (i.factorial : ℝ) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgev0 hG _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := by
        rw [show G ^ (i + k + 1) = G ^ (i + 1) * G ^ k by rw [← pow_add]; congr 1; omega]
        ring

/-- Pointwise estimate for the `q⁻¹` expansion of the product of two outer series, with
the truncation order `J` tied to the size of `q`. -/
private theorem outerProd_formal_pointwise {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O₁ O₂ : SlowChargeOuter r θ₀ α₀ room upper) {G p d₁ C₁ d₂ C₂ : ℝ}
    (hG1 : O₁.gevrey ≤ G) (hG2 : O₂.gevrey ≤ G) (hGone : 1 ≤ G) (hp : 0 < p)
    (hpG : p * G ≤ 1 / 8) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hO₁ : ∀ (i : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (J : ℕ),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖O₁.outer i q ζ w - ∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k‖ ≤
          C₁ * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)))
    (hO₂ : ∀ (i : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (J : ℕ),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖O₂.outer i q ζ w - ∑ k ∈ Finset.range J, O₂.outerFormal i k ζ w * q⁻¹ ^ k‖ ≤
          C₂ * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)))
    (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (J : ℕ)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    (hJ₁ : p * ‖q‖ ≤ 2 * (J : ℝ)) (hJ₂ : (J : ℝ) ≤ p * ‖q‖) :
    ‖(∑ i ∈ Finset.range (j + 1), O₁.outer i q ζ w * O₂.outer (j - i) q ζ w) -
        ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
          O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w) * q⁻¹ ^ k‖ ≤
      3 * (C₁ + 2 * C₂ + 2) * (G ^ (j + 2) * (j.factorial : ℝ)) *
        Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖q‖)) := by
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (outerProd_inner_ne_zero hq)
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
    refine (outerProd_half_pow_le J hJ₁).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hmh (norm_nonneg q)]
  have hx : (J : ℝ) * ‖q⁻¹‖ ≤ p := by
    rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hq0]
    linarith
  have hζ1 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₁.formalRadius :=
    outerProd_ball_mem O₁.formalRadius_gt hζ
  have hζ2 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₂.formalRadius :=
    outerProd_ball_mem O₂.formalRadius_gt hζ
  have hAn : ∀ i : ℕ, ‖O₁.outer i q ζ w‖ ≤ G ^ (i + 1) * (i.factorial : ℝ) := fun i =>
    outerProd_outer_norm O₁ hG1 hq hζ hw i
  have hBn : ∀ l : ℕ, ‖O₂.outer l q ζ w‖ ≤ G ^ (l + 1) * (l.factorial : ℝ) := fun l =>
    outerProd_outer_norm O₂ hG2 hq hζ hw l
  have hA'n : ∀ i k : ℕ, ‖O₁.outerFormal i k ζ w‖ ≤
      G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := fun i k =>
    outerProd_formal_norm O₁ hG1 hζ1 hw i k
  have hB'n : ∀ l k : ℕ, ‖O₂.outerFormal l k ζ w‖ ≤
      G ^ (l + 1) * (l.factorial : ℝ) * (G ^ k * (k.factorial : ℝ)) := fun l k =>
    outerProd_formal_norm O₂ hG2 hζ2 hw l k
  -- error of each outer coefficient in its `q⁻¹` expansion
  have hE : ∀ i : ℕ, ‖O₁.outer i q ζ w - ∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k‖ ≤
      C₁ * G ^ (i + 1) * (i.factorial : ℝ) * e := fun i =>
    (hO₁ i q ζ w J hq hζ hw hJ₁ hJ₂).trans
      (mul_le_mul_of_nonneg_left hE₁
        (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hG0 _)) (Nat.cast_nonneg _)))
  have hF : ∀ l : ℕ, ‖O₂.outer l q ζ w - ∑ k ∈ Finset.range J, O₂.outerFormal l k ζ w * q⁻¹ ^ k‖ ≤
      C₂ * G ^ (l + 1) * (l.factorial : ℝ) * e := fun l =>
    (hO₂ l q ζ w J hq hζ hw hJ₁ hJ₂).trans
      (mul_le_mul_of_nonneg_left hE₂
        (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hG0 _)) (Nat.cast_nonneg _)))
  -- the truncated `q⁻¹` sums are bounded
  have hAh : ∀ i : ℕ, ‖∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k‖ ≤
      2 * (G ^ (i + 1) * (i.factorial : ℝ)) := by
    intro i
    have hsum := outerProd_sum_le J hG0 hpG (norm_nonneg (q⁻¹)) hx
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range J, ‖O₁.outerFormal i k ζ w * q⁻¹ ^ k‖
        ≤ ∑ k ∈ Finset.range J,
            (G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ k * (k.factorial : ℝ) * ‖q⁻¹‖ ^ k) := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul, norm_pow]
          calc ‖O₁.outerFormal i k ζ w‖ * ‖q⁻¹‖ ^ k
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
      O₁.outerFormal i s ζ w * O₂.outerFormal l t ζ w * q⁻¹ ^ (s + t)‖ ≤
      2 * e * ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ (l + 1) * (l.factorial : ℝ))) := by
    intro i l
    have hα : 0 ≤ G ^ (i + 1) * (i.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    have hβ : 0 ≤ G ^ (l + 1) * (l.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    have h := outerProd_cross J hG0 hpG hx hα hβ (fun s => O₁.outerFormal i s ζ w)
      (fun t => O₂.outerFormal l t ζ w) (fun s => hA'n i s) (fun t => hB'n l t)
    refine h.trans ?_
    have hq4 := outerProd_quarter_le J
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
      ‖O₁.outer i q ζ w * O₂.outer (j - i) q ζ w -
          ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
            O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w * q⁻¹ ^ k‖ ≤
        (C₁ + 2 * C₂ + 2) * e *
          ((G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ))) := by
    intro i _
    have hprod := outerProd_mul J (fun k' => O₁.outerFormal i k' ζ w)
      (fun k' => O₂.outerFormal (j - i) k' ζ w) q⁻¹
    have hprod' : (∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
        (∑ k ∈ Finset.range J, O₂.outerFormal (j - i) k ζ w * q⁻¹ ^ k) =
        (∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
          O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w * q⁻¹ ^ k) +
        ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
          O₁.outerFormal i s ζ w * O₂.outerFormal (j - i) t ζ w * q⁻¹ ^ (s + t) := hprod
    have hid : O₁.outer i q ζ w * O₂.outer (j - i) q ζ w -
        ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
          O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w * q⁻¹ ^ k =
        (O₁.outer i q ζ w - ∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
            O₂.outer (j - i) q ζ w +
          (∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
            (O₂.outer (j - i) q ζ w - ∑ k ∈ Finset.range J, O₂.outerFormal (j - i) k ζ w * q⁻¹ ^ k) +
          ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
            O₁.outerFormal i s ζ w * O₂.outerFormal (j - i) t ζ w * q⁻¹ ^ (s + t) := by
      linear_combination hprod'
    rw [hid]
    have h1 : ‖(O₁.outer i q ζ w - ∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
        O₂.outer (j - i) q ζ w‖ ≤
        C₁ * G ^ (i + 1) * (i.factorial : ℝ) * e * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul (hE i) (hBn (j - i)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hG0 _)) (Nat.cast_nonneg _)) he0)
    have h2 : ‖(∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
        (O₂.outer (j - i) q ζ w - ∑ k ∈ Finset.range J, O₂.outerFormal (j - i) k ζ w * q⁻¹ ^ k)‖ ≤
        2 * (G ^ (i + 1) * (i.factorial : ℝ)) *
          (C₂ * G ^ ((j - i) + 1) * ((j - i).factorial : ℝ) * e) := by
      rw [norm_mul]
      exact mul_le_mul (hAh i) (hF (j - i)) (norm_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)))
    have h3 := hcross i (j - i)
    calc _ ≤ ‖(O₁.outer i q ζ w - ∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
            O₂.outer (j - i) q ζ w‖ +
          ‖(∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k) *
            (O₂.outer (j - i) q ζ w - ∑ k ∈ Finset.range J, O₂.outerFormal (j - i) k ζ w * q⁻¹ ^ k)‖ +
          ‖∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
            O₁.outerFormal i s ζ w * O₂.outerFormal (j - i) t ζ w * q⁻¹ ^ (s + t)‖ :=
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
  have hsplit : (∑ i ∈ Finset.range (j + 1), O₁.outer i q ζ w * O₂.outer (j - i) q ζ w) -
      ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
        O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w) * q⁻¹ ^ k =
      ∑ i ∈ Finset.range (j + 1), (O₁.outer i q ζ w * O₂.outer (j - i) q ζ w -
        ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
          O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w * q⁻¹ ^ k) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsplit]
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), ‖O₁.outer i q ζ w * O₂.outer (j - i) q ζ w -
          ∑ k ∈ Finset.range J, ∑ k' ∈ Finset.range (k + 1),
            O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w * q⁻¹ ^ k‖ :=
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
          (mul_le_mul_of_nonneg_left (outerProd_fact_sum_le_real j) (pow_nonneg hG0 _))
          (mul_nonneg (by linarith) he0)
    _ = 3 * (C₁ + 2 * C₂ + 2) * (G ^ (j + 2) * (j.factorial : ℝ)) * e := by ring

/-- Pointwise estimate for the link of the product, with the same truncation order for both
factors. -/
private theorem outerProd_link_pointwise {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r))
    (O₁ O₂ : SlowChargeOuter r θ₀ α₀ room upper) {f₁ f₂ : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    {G p T₁ d₁ C₁ T₂ d₂ C₂ : ℝ} (hG1 : O₁.gevrey ≤ G) (hG2 : O₂.gevrey ≤ G) (hGone : 1 ≤ G)
    (hp : 0 < p) (hpG : p * G ≤ 1 / 8) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂)
    (hL₁ : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₁ < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, p * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖Q‖ →
          ‖f₁ R q Q w - ∑ j ∈ Finset.range J, O₁.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
            C₁ * Real.exp (-(d₁ * ‖Q‖)))
    (hL₂ : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₂ < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, p * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖Q‖ →
          ‖f₂ R q Q w - ∑ j ∈ Finset.range J, O₂.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
            C₂ * Real.exp (-(d₂ * ‖Q‖)))
    (q Q : ℂ) (hQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hT : max T₁ T₂ < ‖Q‖) (w : ComplexSpace a) (hw : w ∈ room) (R : ℝ)
    (hR₁ : ‖Q‖ ≤ 4 * 2 * R) (hR₂ : R ≤ 4 * 2 * ‖Q‖) (hR₃ : ‖q‖ < 2 * R) (J : ℕ)
    (hJ₁ : p * ‖Q‖ ≤ 2 * (J : ℝ)) (hJ₂ : (J : ℝ) ≤ p * ‖Q‖) :
    ‖f₁ R q Q w * f₂ R q Q w - ∑ j ∈ Finset.range J,
        (∑ i ∈ Finset.range (j + 1), O₁.outer i q (chargeArguments d q Q) w *
          O₂.outer (j - i) q (chargeArguments d q Q) w) * Q⁻¹ ^ j‖ ≤
      (C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2) *
        Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖Q‖)) := by
  have hζ : chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := hargs q Q hQ
  have hQw : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper := hQ
  simp only [additiveWideClockRoom, Set.mem_setOf_eq] at hQ
  obtain ⟨hq1, hq2, -, hq4, -⟩ := hQ
  have hqI : q ∈ additiveInnerRoom θ₀ α₀ upper := by
    simp only [additiveInnerRoom, Set.mem_setOf_eq]
    exact ⟨hq1, hq4⟩
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (outerProd_inner_ne_zero hqI)
  have hQpos : 0 < ‖Q‖ := by linarith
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
    refine (outerProd_half_pow_le J hJ₁).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hmh (norm_nonneg Q)]
  have hAn : ∀ s : ℕ, ‖O₁.outer s q (chargeArguments d q Q) w‖ ≤ G * (G ^ s * (s.factorial : ℝ)) :=
    fun s => (outerProd_outer_norm O₁ hG1 hqI hζ hw s).trans (le_of_eq (by ring))
  have hBn : ∀ t : ℕ, ‖O₂.outer t q (chargeArguments d q Q) w‖ ≤ G * (G ^ t * (t.factorial : ℝ)) :=
    fun t => (outerProd_outer_norm O₂ hG2 hqI hζ hw t).trans (le_of_eq (by ring))
  have hS1 : ‖∑ s ∈ Finset.range J, O₁.outer s q (chargeArguments d q Q) w * Q⁻¹ ^ s‖ ≤ 2 * G := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s ∈ Finset.range J, ‖O₁.outer s q (chargeArguments d q Q) w * Q⁻¹ ^ s‖
        ≤ ∑ s ∈ Finset.range J, G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by
          apply Finset.sum_le_sum
          intro s _
          rw [norm_mul, norm_pow]
          calc ‖O₁.outer s q (chargeArguments d q Q) w‖ * ‖Q⁻¹‖ ^ s
              ≤ (G * (G ^ s * (s.factorial : ℝ))) * ‖Q⁻¹‖ ^ s :=
                mul_le_mul_of_nonneg_right (hAn s) (pow_nonneg (norm_nonneg _) _)
            _ = G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by ring
      _ = G * ∑ s ∈ Finset.range J, G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s := by
          rw [Finset.mul_sum]
      _ ≤ G * 2 := mul_le_mul_of_nonneg_left (outerProd_sum_le J hG0 hpG (norm_nonneg _) hx) hG0
      _ = 2 * G := by ring
  have hS2 : ‖∑ s ∈ Finset.range J, O₂.outer s q (chargeArguments d q Q) w * Q⁻¹ ^ s‖ ≤ 2 * G := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s ∈ Finset.range J, ‖O₂.outer s q (chargeArguments d q Q) w * Q⁻¹ ^ s‖
        ≤ ∑ s ∈ Finset.range J, G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by
          apply Finset.sum_le_sum
          intro s _
          rw [norm_mul, norm_pow]
          calc ‖O₂.outer s q (chargeArguments d q Q) w‖ * ‖Q⁻¹‖ ^ s
              ≤ (G * (G ^ s * (s.factorial : ℝ))) * ‖Q⁻¹‖ ^ s :=
                mul_le_mul_of_nonneg_right (hBn s) (pow_nonneg (norm_nonneg _) _)
            _ = G * (G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s) := by ring
      _ = G * ∑ s ∈ Finset.range J, G ^ s * (s.factorial : ℝ) * ‖Q⁻¹‖ ^ s := by
          rw [Finset.mul_sum]
      _ ≤ G * 2 := mul_le_mul_of_nonneg_left (outerProd_sum_le J hG0 hpG (norm_nonneg _) hx) hG0
      _ = 2 * G := by ring
  have hf₁ := hL₁ q Q hQw (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR₁ hR₂ hR₃ J hJ₁ hJ₂
  have hf₂ := hL₂ q Q hQw (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR₁ hR₂ hR₃ J hJ₁ hJ₂
  have hX : ‖∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
      O₁.outer s q (chargeArguments d q Q) w * O₂.outer t q (chargeArguments d q Q) w * Q⁻¹ ^ (s + t)‖ ≤
      (J : ℝ) * J * (G * G * (1 / 4) ^ J) :=
    outerProd_cross J hG0 hpG hx hG0 hG0 (fun s => O₁.outer s q (chargeArguments d q Q) w)
      (fun t => O₂.outer t q (chargeArguments d q Q) w) hAn hBn
  have hprod := outerProd_mul J (fun s => O₁.outer s q (chargeArguments d q Q) w)
    (fun t => O₂.outer t q (chargeArguments d q Q) w) Q⁻¹
  have htrunc : ∑ j ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1),
      O₁.outer i q (chargeArguments d q Q) w * O₂.outer (j - i) q (chargeArguments d q Q) w) *
        Q⁻¹ ^ j =
      ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1),
        O₁.outer i q (chargeArguments d q Q) w * O₂.outer (k - i) q (chargeArguments d q Q) w *
          Q⁻¹ ^ k) := by
    simp only [Finset.sum_mul]
  rw [htrunc]
  set S₁ := ∑ s ∈ Finset.range J, O₁.outer s q (chargeArguments d q Q) w * Q⁻¹ ^ s with hS₁def
  set S₂ := ∑ s ∈ Finset.range J, O₂.outer s q (chargeArguments d q Q) w * Q⁻¹ ^ s with hS₂def
  set X := ∑ s ∈ Finset.range J, ∑ t ∈ Finset.Ico (J - s) J,
      O₁.outer s q (chargeArguments d q Q) w * O₂.outer t q (chargeArguments d q Q) w *
        Q⁻¹ ^ (s + t) with hXdef
  set T := ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1),
      O₁.outer i q (chargeArguments d q Q) w * O₂.outer (k - i) q (chargeArguments d q Q) w *
        Q⁻¹ ^ k) with hTdef
  have hprod' : S₁ * S₂ = T + X := hprod
  have hid : f₁ R q Q w * f₂ R q Q w - T =
      (f₁ R q Q w - S₁) * f₂ R q Q w + S₁ * (f₂ R q Q w - S₂) + X := by
    linear_combination hprod'
  rw [hid]
  have hA_bd : ‖(f₁ R q Q w - S₁) * f₂ R q Q w‖ ≤ C₁ * e * (2 * G + C₂) := by
    rw [norm_mul]
    have hf₂n : ‖f₂ R q Q w‖ ≤ 2 * G + C₂ := by
      have hsplit2 : f₂ R q Q w = S₂ + (f₂ R q Q w - S₂) := by ring
      have hdiff : ‖f₂ R q Q w - S₂‖ ≤ C₂ := hf₂.trans (mul_le_of_le_one_right hC₂ hE₂one)
      calc ‖f₂ R q Q w‖ = ‖S₂ + (f₂ R q Q w - S₂)‖ := by rw [← hsplit2]
        _ ≤ ‖S₂‖ + ‖f₂ R q Q w - S₂‖ := norm_add_le _ _
        _ ≤ 2 * G + C₂ := by linarith
    calc ‖f₁ R q Q w - S₁‖ * ‖f₂ R q Q w‖ ≤ (C₁ * e) * (2 * G + C₂) :=
          mul_le_mul (hf₁.trans (mul_le_mul_of_nonneg_left hE₁ hC₁)) hf₂n (norm_nonneg _)
            (mul_nonneg hC₁ he0)
      _ = C₁ * e * (2 * G + C₂) := by ring
  have hB_bd : ‖S₁ * (f₂ R q Q w - S₂)‖ ≤ 2 * G * (C₂ * e) := by
    rw [norm_mul]
    exact mul_le_mul hS1 (hf₂.trans (mul_le_mul_of_nonneg_left hE₂ hC₂)) (norm_nonneg _)
      (by linarith)
  have hR_bd : ‖X‖ ≤ 2 * G ^ 2 * e := by
    calc ‖X‖ ≤ (J : ℝ) * J * (G * G * (1 / 4) ^ J) := hX
      _ = (G * G) * ((J : ℝ) * J * (1 / 4) ^ J) := by ring
      _ ≤ (G * G) * (2 * (1 / 2) ^ J) :=
          mul_le_mul_of_nonneg_left (outerProd_quarter_le J) (mul_nonneg hG0 hG0)
      _ ≤ (G * G) * (2 * e) :=
          mul_le_mul_of_nonneg_left (by linarith [hhalf]) (mul_nonneg hG0 hG0)
      _ = 2 * G ^ 2 * e := by ring
  calc ‖(f₁ R q Q w - S₁) * f₂ R q Q w + S₁ * (f₂ R q Q w - S₂) + X‖
      ≤ ‖(f₁ R q Q w - S₁) * f₂ R q Q w‖ + ‖S₁ * (f₂ R q Q w - S₂)‖ + ‖X‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C₁ * e * (2 * G + C₂) + 2 * G * (C₂ * e) + 2 * G ^ 2 * e :=
        add_le_add (add_le_add hA_bd hB_bd) hR_bd
    _ = (C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2) * e := by ring

/-- Analyticity of a finite sum of functions. -/
private theorem outerProd_analytic_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Set E) (N : Finset ι) (f : ι → E → ℂ)
    (h : ∀ i ∈ N, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun x => ∑ i ∈ N, f i x) s := by
  have := Finset.analyticOnNhd_sum (𝕜 := ℂ) N h
  convert this using 1
  ext x
  simp [Finset.sum_apply]

/-- The Cauchy product of the outer series of two factors. -/
private def outerProdOuter {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O₁ O₂ : SlowChargeOuter r θ₀ α₀ room upper) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) : ℂ :=
  ∑ i ∈ Finset.range (j + 1), O₁.outer i q ζ w * O₂.outer (j - i) q ζ w

/-- The Cauchy product of the `q⁻¹` expansions of two factors. -/
private def outerProdFormal {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O₁ O₂ : SlowChargeOuter r θ₀ α₀ room upper) (j k : ℕ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) : ℂ :=
  ∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
    O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w

/-- The product of two actual outer quantities with outer series has the Cauchy-product outer series.
Proof sketch: `outer j := ∑_{i ≤ j} O₁.outer i · O₂.outer (j - i)`,
`outerFormal j k := ∑_{i ≤ j} ∑_{k' ≤ k} O₁.outerFormal i k' · O₂.outerFormal (j - i) (k - k')`,
`formalRadius := min`, `gevrey := 9 * (max g₁ g₂) ^ 2` (`∑_{i ≤ j} i! (j-i)! ≤ 3 j!`). `outer_formal`: product of the
two `q⁻¹` truncations (errors from `O₁.outer_formal`, `O₂.outer_formal`), cross terms `k + k' ≥ J` bounded with
`m! ‖q‖^{-m} ≤ (2 p)^m` for `m < 2 J ≤ 2 p ‖q‖` once `8 g p ≤ 1` (as in `exists_fringeCoeff_innerFormal`).
Link: `f₁ f₂ - Σ(O₁ O₂) = (f₁ - Σ O₁) f₂ + Σ O₁ (f₂ - Σ O₂) + (Σ O₁ Σ O₂ - Σ (O₁ O₂))`; at the actual arguments
(`hargs`) `‖Σ_{j<J} O_i.outer j Q⁻¹^j‖ ≤ 2 g_i` for `p ≤ 1/(2 g_i)` (`outer_bound`, `j! ≤ J^j`), so `‖f₂‖ ≤ 2 g₂ + C₂`;
the cross terms of the `Q⁻¹` Cauchy product are bounded the same way with `‖Q‖ ≥ 1`.
Source: `06-additive.tex:1162–1196` (Gevrey products). -/
theorem SlowChargeOuter.exists_mul_link {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r))
    {O₁ O₂ : SlowChargeOuter r θ₀ α₀ room upper} {f₁ f₂ : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (h₁ : SlowChargeOuterLink d s₀ O₁ f₁) (h₂ : SlowChargeOuterLink d s₀ O₂ f₂) :
    ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
      SlowChargeOuterLink d s₀ O (fun R q Q w => f₁ R q Q w * f₂ R q Q w) := by
  classical
  unfold SlowChargeOuterLink at h₁ h₂
  obtain ⟨P₁, hP₁, H₁⟩ := h₁
  obtain ⟨P₂, hP₂, H₂⟩ := h₂
  obtain ⟨PA, hPA, HA⟩ := O₁.outer_formal
  obtain ⟨PB, hPB, HB⟩ := O₂.outer_formal
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set G : ℝ := max O₁.gevrey O₂.gevrey with hGdef
  have hG1 : O₁.gevrey ≤ G := le_max_left _ _
  have hG2 : O₂.gevrey ≤ G := le_max_right _ _
  have hGone : 1 ≤ G := le_trans O₁.one_le_gevrey hG1
  have hG0 : 0 ≤ G := by linarith
  have hGne : G ≠ 0 := ne_of_gt (by linarith)
  have hGpos : 0 < 1 / (8 * G) := div_pos one_pos (by linarith)
  set P : ℝ := min (min (min PA PB) (min P₁ P₂)) (1 / (8 * G)) with hPdef
  have hP : 0 < P := lt_min (lt_min (lt_min hPA hPB) (lt_min hP₁ hP₂)) hGpos
  have hPG : P * G ≤ 1 / 8 := by
    have h1 : P ≤ 1 / (8 * G) := min_le_right _ _
    calc P * G ≤ 1 / (8 * G) * G := mul_le_mul_of_nonneg_right h1 hG0
      _ = 1 / 8 := by field_simp
  have hPA' : P ≤ PA := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hPB' : P ≤ PB := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hP₁' : P ≤ P₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP₂' : P ≤ P₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- analyticity
  have hOuterAn : ∀ j : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
      ∑ i ∈ Finset.range (j + 1), O₁.outer i p.1 p.2.1 p.2.2 * O₂.outer (j - i) p.1 p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room) := fun j =>
    outerProd_analytic_sum _ _
      (fun i (p : ℂ × (Fin 5 → ℂ) × ComplexSpace a) =>
        O₁.outer i p.1 p.2.1 p.2.2 * O₂.outer (j - i) p.1 p.2.1 p.2.2)
      (fun i _ => (O₁.outer_analytic i).mul (O₂.outer_analytic (j - i)))
  have hFormalAn : ∀ j k : ℕ, AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      ∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
        O₁.outerFormal i k' p.1 p.2 * O₂.outerFormal (j - i) (k - k') p.1 p.2)
      (Metric.ball 0 (min O₁.formalRadius O₂.formalRadius) ×ˢ room) := by
    intro j k
    have hs1 : Metric.ball (0 : Fin 5 → ℂ) (min O₁.formalRadius O₂.formalRadius) ×ˢ room ⊆
        Metric.ball (0 : Fin 5 → ℂ) O₁.formalRadius ×ˢ room :=
      Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl
    have hs2 : Metric.ball (0 : Fin 5 → ℂ) (min O₁.formalRadius O₂.formalRadius) ×ˢ room ⊆
        Metric.ball (0 : Fin 5 → ℂ) O₂.formalRadius ×ˢ room :=
      Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) subset_rfl
    exact outerProd_analytic_sum _ _
      (fun i (p : (Fin 5 → ℂ) × ComplexSpace a) => ∑ k' ∈ Finset.range (k + 1),
        O₁.outerFormal i k' p.1 p.2 * O₂.outerFormal (j - i) (k - k') p.1 p.2)
      (fun i _ => outerProd_analytic_sum _ _
        (fun k' (p : (Fin 5 → ℂ) × ComplexSpace a) =>
          O₁.outerFormal i k' p.1 p.2 * O₂.outerFormal (j - i) (k - k') p.1 p.2)
        (fun k' _ => ((O₁.outerFormal_analytic i k').mono hs1).mul
          ((O₂.outerFormal_analytic (j - i) (k - k')).mono hs2)))
  -- bound of the outer series
  have hOB : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
      ‖∑ i ∈ Finset.range (j + 1), O₁.outer i q ζ w * O₂.outer (j - i) q ζ w‖ ≤
        (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
    intro j q ζ w hq hζ hw
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), ‖O₁.outer i q ζ w * O₂.outer (j - i) q ζ w‖ ≤
        G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      have hpow : G ^ (j + 2) = G ^ (i + 1) * G ^ ((j - i) + 1) := by
        rw [← pow_add]; congr 1; omega
      calc ‖O₁.outer i q ζ w‖ * ‖O₂.outer (j - i) q ζ w‖
          ≤ (G ^ (i + 1) * (i.factorial : ℝ)) * (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ)) :=
            mul_le_mul (outerProd_outer_norm O₁ hG1 hq hζ hw i)
              (outerProd_outer_norm O₂ hG2 hq hζ hw (j - i)) (norm_nonneg _)
              (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _))
        _ = G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) := by
            rw [hpow]; ring
    calc ∑ i ∈ Finset.range (j + 1), ‖O₁.outer i q ζ w * O₂.outer (j - i) q ζ w‖
        ≤ ∑ i ∈ Finset.range (j + 1), G ^ (j + 2) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = G ^ (j + 2) * ∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) * ((j - i).factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ G ^ (j + 2) * (3 * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (outerProd_fact_sum_le_real j) (pow_nonneg hG0 _)
      _ ≤ (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
          have h9 := outerProd_pow_le hGone j
          have hf : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
          have hG' : 0 ≤ G ^ (j + 2) := pow_nonneg hG0 _
          nlinarith [mul_le_mul_of_nonneg_right h9 hf, mul_nonneg hG' hf]
  -- bound of the `q⁻¹` expansion coefficients
  have hFB : ∀ (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      ζ ∈ Metric.ball 0 (min O₁.formalRadius O₂.formalRadius) → w ∈ room →
      ‖∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
        O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w‖ ≤
        (9 * G ^ 2) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
    intro j k ζ w hζ hw
    have hζ1 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₁.formalRadius :=
      Metric.ball_subset_ball (min_le_left _ _) hζ
    have hζ2 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O₂.formalRadius :=
      Metric.ball_subset_ball (min_le_right _ _) hζ
    have hterm : ∀ i ∈ Finset.range (j + 1), ∀ k' ∈ Finset.range (k + 1),
        ‖O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w‖ ≤
          G ^ (j + k + 2) * (((i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
            ((k'.factorial : ℝ) * ((k - k').factorial : ℝ))) := by
      intro i hi k' hk'
      rw [Finset.mem_range] at hi hk'
      rw [norm_mul]
      have hpow : G ^ (j + k + 2) = G ^ (i + 1) * G ^ k' * (G ^ ((j - i) + 1) * G ^ (k - k')) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      calc ‖O₁.outerFormal i k' ζ w‖ * ‖O₂.outerFormal (j - i) (k - k') ζ w‖
          ≤ (G ^ (i + 1) * (i.factorial : ℝ) * (G ^ k' * (k'.factorial : ℝ))) *
              (G ^ ((j - i) + 1) * ((j - i).factorial : ℝ) * (G ^ (k - k') * ((k - k').factorial : ℝ))) :=
            mul_le_mul (outerProd_formal_norm O₁ hG1 hζ1 hw i k')
              (outerProd_formal_norm O₂ hG2 hζ2 hw (j - i) (k - k')) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _))
                (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)))
        _ = G ^ (j + k + 2) * (((i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
              ((k'.factorial : ℝ) * ((k - k').factorial : ℝ))) := by
            rw [hpow]; ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (j + 1), ‖∑ k' ∈ Finset.range (k + 1),
          O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w‖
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
          exact mul_le_mul (outerProd_fact_sum_le_real j) (outerProd_fact_sum_le_real k)
            (Finset.sum_nonneg fun k' _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by positivity)
      _ = 9 * G ^ (j + k + 2) * ((j.factorial : ℝ) * (k.factorial : ℝ)) := by ring
      _ ≤ (9 * G ^ 2) ^ (j + k + 1) * ((j.factorial : ℝ) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (outerProd_pow_le hGone (j + k)) (by positivity)
      _ = (9 * G ^ 2) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by ring
  -- the `outer_formal` field
  have hOF : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion →
      proportion ≤ proportion₀ → ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖(∑ i ∈ Finset.range (j + 1), O₁.outer i q ζ w * O₂.outer (j - i) q ζ w) -
                ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (k + 1),
                  O₁.outerFormal i k' ζ w * O₂.outerFormal (j - i) (k - k') ζ w) * q⁻¹ ^ k‖ ≤
              constant * (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) *
                Real.exp (-(decay * ‖q‖)) := by
    refine ⟨P, hP, fun p hp hpP => ?_⟩
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := HA p hp (hpP.trans hPA')
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := HB p hp (hpP.trans hPB')
    have hpG' : p * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hpP hG0).trans hPG
    have hm0 : 0 < min (min d₁ d₂) (Real.log 2 * p / 2) :=
      lt_min (lt_min hd₁ hd₂) (div_pos (mul_pos hl hp) two_pos)
    refine ⟨min (min d₁ d₂) (Real.log 2 * p / 2), 3 * (C₁ + 2 * C₂ + 2), hm0, by linarith,
      fun j q ζ w hq hζ hw J hJ₁ hJ₂ => ?_⟩
    have hO₁ : ∀ (i : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (J : ℕ),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖O₁.outer i q ζ w - ∑ k ∈ Finset.range J, O₁.outerFormal i k ζ w * q⁻¹ ^ k‖ ≤
          C₁ * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)) := by
      intro i q ζ w J hq hζ hw hJ₁ hJ₂
      refine (hb₁ i q ζ w hq hζ hw J hJ₁ hJ₂).trans ?_
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_trans zero_le_one O₁.one_le_gevrey) hG1 (i + 1)) hC₁.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
        (Real.exp_pos _).le
    have hO₂ : ∀ (i : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (J : ℕ),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖O₂.outer i q ζ w - ∑ k ∈ Finset.range J, O₂.outerFormal i k ζ w * q⁻¹ ^ k‖ ≤
          C₂ * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)) := by
      intro i q ζ w J hq hζ hw hJ₁ hJ₂
      refine (hb₂ i q ζ w hq hζ hw J hJ₁ hJ₂).trans ?_
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_trans zero_le_one O₂.one_le_gevrey) hG2 (i + 1)) hC₂.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
        (Real.exp_pos _).le
    refine (outerProd_formal_pointwise O₁ O₂ hG1 hG2 hGone hp hpG' hC₁.le hC₂.le hd₁ hd₂
      hO₁ hO₂ j q ζ w J hq hζ hw hJ₁ hJ₂).trans ?_
    have hpow : G ^ (j + 2) ≤ (9 * G ^ 2) ^ (j + 1) := by
      have h9 := outerProd_pow_le hGone j
      linarith [pow_nonneg hG0 (j + 2)]
    have hF0 : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    have hE0 : 0 ≤ Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖q‖)) :=
      (Real.exp_pos _).le
    have hK3 : 0 ≤ 3 * (C₁ + 2 * C₂ + 2) := by linarith
    calc 3 * (C₁ + 2 * C₂ + 2) * (G ^ (j + 2) * (j.factorial : ℝ)) *
          Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖q‖))
        ≤ 3 * (C₁ + 2 * C₂ + 2) * ((9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ)) *
            Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖q‖)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hF0) hK3) hE0
      _ = 3 * (C₁ + 2 * C₂ + 2) * (9 * G ^ 2) ^ (j + 1) * (j.factorial : ℝ) *
            Real.exp (-(min (min d₁ d₂) (Real.log 2 * p / 2) * ‖q‖)) := by ring
  refine ⟨{ outer := outerProdOuter O₁ O₂
            outerFormal := outerProdFormal O₁ O₂
            formalRadius := min O₁.formalRadius O₂.formalRadius
            formalRadius_gt := lt_min O₁.formalRadius_gt O₂.formalRadius_gt
            gevrey := 9 * G ^ 2
            one_le_gevrey := by nlinarith
            outer_analytic := hOuterAn
            outer_bound := hOB
            outerFormal_analytic := hFormalAn
            outerFormal_bound := hFB
            outer_formal := hOF }, ?_⟩
  unfold SlowChargeOuterLink
  refine ⟨P, hP, fun p hp hpP => ?_⟩
  obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hL₁⟩ := H₁ p hp (hpP.trans hP₁')
  obtain ⟨T₂, d₂, C₂, hd₂, hC₂, hL₂⟩ := H₂ p hp (hpP.trans hP₂')
  have hpG' : p * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hpP hG0).trans hPG
  have hm0 : 0 < min (min d₁ d₂) (Real.log 2 * p / 2) :=
    lt_min (lt_min hd₁ hd₂) (div_pos (mul_pos hl hp) two_pos)
  have hK : 0 < C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2 := by
    have h1 : 0 < C₁ * (2 * G + C₂) := mul_pos hC₁ (by linarith)
    have h2 : 0 ≤ 2 * G * C₂ := mul_nonneg (by linarith) hC₂.le
    have h3 : 0 < 2 * G ^ 2 := by nlinarith
    linarith
  refine ⟨max T₁ T₂, min (min d₁ d₂) (Real.log 2 * p / 2), C₁ * (2 * G + C₂) + 2 * G * C₂ + 2 * G ^ 2,
    hm0, hK, fun q Q hQ hT w hw R hR₁ hR₂ hR₃ J hJ₁ hJ₂ => ?_⟩
  exact outerProd_link_pointwise hargs O₁ O₂ hG1 hG2 hGone hp hpG' hC₁.le hC₂.le hd₁ hd₂
    hL₁ hL₂ q Q hQ hT w hw R hR₁ hR₂ hR₃ J hJ₁ hJ₂

end Hilbert16.AdditiveA
