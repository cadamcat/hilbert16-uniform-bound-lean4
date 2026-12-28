import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # Products of inner factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Truncated Cauchy product: the product of two truncated power series equals the truncated
Cauchy product, plus the tail of the convolution at degrees `N ≤ k ≤ 2N`. -/
private lemma truncCauchy_eq (a b : ℕ → ℂ) (x : ℂ) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i * x ^ i) * (∑ j ∈ Finset.range N, b j * x ^ j) =
      ∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * x ^ k +
        ∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
          (if i < N then a i else 0) * (if k - i < N then b (k - i) else 0)) * x ^ k := by
  let PA : Polynomial ℂ := ∑ i ∈ Finset.range N, Polynomial.C (a i) * Polynomial.X ^ i
  let PB : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.C (b j) * Polynomial.X ^ j
  have hPA : ∀ i, PA.coeff i = if i < N then a i else 0 := by
    intro i
    simp [PA, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hPB : ∀ j, PB.coeff j = if j < N then b j else 0 := by
    intro j
    simp [PB, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hdegA : PA.natDegree ≤ N := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have := Finset.mem_range.1 hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hdegB : PB.natDegree ≤ N := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have := Finset.mem_range.1 hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hdeg : (PA * PB).natDegree < 2 * N + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add hdegA hdegB)) (by omega)
  have hev : Polynomial.eval x (PA * PB) =
      (∑ i ∈ Finset.range N, a i * x ^ i) * (∑ j ∈ Finset.range N, b j * x ^ j) := by
    simp [PA, PB, Polynomial.eval_finset_sum, Polynomial.eval_mul]
  have hcoeff : ∀ k, (PA * PB).coeff k =
      ∑ i ∈ Finset.range (k + 1), (if i < N then a i else 0) *
        (if k - i < N then b (k - i) else 0) := by
    intro k
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PA.coeff i * PB.coeff j) k]
    simp only [hPA, hPB]
  rw [← hev, Polynomial.eval_eq_sum_range' hdeg x,
    ← Finset.sum_range_add_sum_Ico _ (show N ≤ 2 * N + 1 by omega)]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [hcoeff k]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [if_pos (by omega), if_pos (by omega)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [hcoeff k]

/-- Tail of the truncated Cauchy product, with coefficients bounded by `A G^i i!` and `B G^j j!`. -/
private lemma truncTail_factorial_bound (a b : ℕ → ℂ) (A B G : ℝ) (N : ℕ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (ha : ∀ i, i < N → ‖a i‖ ≤ A * G ^ i * (i.factorial : ℝ))
    (hb : ∀ j, j < N → ‖b j‖ ≤ B * G ^ j * (j.factorial : ℝ)) (x : ℂ) :
    ‖∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
        (if i < N then a i else 0) * (if k - i < N then b (k - i) else 0)) * x ^ k‖ ≤
      ∑ k ∈ Finset.Ico N (2 * N + 1), ((k : ℝ) + 1) * (A * B) * G ^ k *
        (k.factorial : ℝ) * ‖x‖ ^ k := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg x) k)
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1), ‖(if i < N then a i else 0) *
      (if k - i < N then b (k - i) else 0)‖ ≤ A * B * G ^ k * (k.factorial : ℝ) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hfa : 0 ≤ A * G ^ i * (i.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hA (pow_nonneg hG _)) (Nat.cast_nonneg _)
    have hfb : 0 ≤ B * G ^ (k - i) * ((k - i).factorial : ℝ) :=
      mul_nonneg (mul_nonneg hB (pow_nonneg hG _)) (Nat.cast_nonneg _)
    have hA' : ‖(if i < N then a i else 0)‖ ≤ A * G ^ i * (i.factorial : ℝ) := by
      split_ifs with hiN
      · exact ha i hiN
      · simpa using hfa
    have hB' : ‖(if k - i < N then b (k - i) else 0)‖ ≤
        B * G ^ (k - i) * ((k - i).factorial : ℝ) := by
      split_ifs with hjN
      · exact hb (k - i) hjN
      · simpa using hfb
    rw [norm_mul]
    refine (mul_le_mul hA' hB' (norm_nonneg _) hfa).trans ?_
    have hfac : (i.factorial : ℝ) * ((k - i).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos k)
        (Nat.factorial_mul_factorial_dvd_factorial hik)
    have hpow : G ^ i * G ^ (k - i) = G ^ k := by
      rw [← pow_add]; congr 1; omega
    calc A * G ^ i * (i.factorial : ℝ) * (B * G ^ (k - i) * ((k - i).factorial : ℝ))
        = A * B * (G ^ i * G ^ (k - i)) * ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) := by
          ring
      _ = A * B * G ^ k * ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) := by rw [hpow]
      _ ≤ A * B * G ^ k * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hA hB) (pow_nonneg hG _))
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  linarith [hsum]

/-- Geometric sums of `(1/2)^k` over `Ico N M`. -/
private lemma geom_Ico_half (N : ℕ) : ∀ M, N ≤ M →
    ∑ k ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ k = 2 * ((1 / 2) ^ N - (1 / 2) ^ M) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [Finset.sum_Ico_succ_top hM, ih]; ring

/-- Auxiliary bound `k + 1 ≤ 2 · 2^k`. -/
private lemma nat_succ_le_two_mul_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    nlinarith

/-- The geometric tail: with the proportion constraint `2 p G ≤ 1/4` and `N ≤ p ‖q‖ ≤ 2N`,
the factorial tail with the weight `‖q⁻¹‖^k` is at most `4 A B (1/2)^N`. -/
private lemma truncTail_geom_bound (A B G p : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 1 ≤ G)
    (hp : 0 < p) (hpG : 2 * p * G ≤ 1 / 4) (N : ℕ) (q : ℂ) (hq : 0 < ‖q‖)
    (hN : (N : ℝ) ≤ p * ‖q‖) :
    ∑ k ∈ Finset.Ico N (2 * N + 1), ((k : ℝ) + 1) * (A * B) * G ^ k *
        (k.factorial : ℝ) * ‖q⁻¹‖ ^ k ≤ 4 * (A * B) * (1 / 2) ^ N := by
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hG0 : 0 ≤ G := by linarith
  have key : ∀ k ∈ Finset.Ico N (2 * N + 1), ((k : ℝ) + 1) * (A * B) * G ^ k *
      (k.factorial : ℝ) * ‖q⁻¹‖ ^ k ≤ 2 * (A * B) * (1 / 2) ^ k := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    have hkr : (k : ℝ) ≤ 2 * p * ‖q‖ := by
      have h2 : (k : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : k ≤ 2 * N)
      linarith
    have hf : (k.factorial : ℝ) ≤ (2 * p * ‖q‖) ^ k := by
      have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkr k)
    have hinv : (k.factorial : ℝ) * ‖q⁻¹‖ ^ k ≤ (2 * p) ^ k := by
      rw [norm_inv, inv_pow, ← div_eq_mul_inv]
      calc (k.factorial : ℝ) / ‖q‖ ^ k ≤ (2 * p * ‖q‖) ^ k / ‖q‖ ^ k :=
            div_le_div_of_nonneg_right hf (by positivity)
        _ = (2 * p) ^ k := by
            rw [mul_pow, mul_div_assoc, div_self (pow_ne_zero k hq.ne'), mul_one]
    have hGp : G ^ k * (2 * p) ^ k ≤ (1 / 4) ^ k := by
      rw [mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hp.le) hG0) hpG k
    have hterm : G ^ k * ((k.factorial : ℝ) * ‖q⁻¹‖ ^ k) ≤ (1 / 4) ^ k :=
      (mul_le_mul_of_nonneg_left hinv (pow_nonneg hG0 k)).trans hGp
    have hq14 : ((k : ℝ) + 1) * (1 / 4) ^ k ≤ 2 * (1 / 2) ^ k := by
      have hsq : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by
        rw [← mul_pow]; norm_num
      have h2pow : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
        rw [← mul_pow]; norm_num
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      rw [hsq]
      calc ((k : ℝ) + 1) * ((1 / 2) ^ k * (1 / 2) ^ k)
          = (((k : ℝ) + 1) * (1 / 2) ^ k) * (1 / 2) ^ k := by ring
        _ ≤ (((2 : ℝ) * 2 ^ k) * (1 / 2) ^ k) * (1 / 2) ^ k := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul_of_nonneg_right (nat_succ_le_two_mul_two_pow k) hpos
        _ = 2 * (1 / 2) ^ k := by
            calc ((2 : ℝ) * 2 ^ k * (1 / 2) ^ k) * (1 / 2) ^ k
                = 2 * ((1 / 2) ^ k * 2 ^ k) * (1 / 2) ^ k := by ring
              _ = 2 * (1 / 2) ^ k := by rw [h2pow]; ring
    calc ((k : ℝ) + 1) * (A * B) * G ^ k * (k.factorial : ℝ) * ‖q⁻¹‖ ^ k
        = (A * B) * (((k : ℝ) + 1) * (G ^ k * ((k.factorial : ℝ) * ‖q⁻¹‖ ^ k))) := by ring
      _ ≤ (A * B) * (((k : ℝ) + 1) * (1 / 4) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm (by positivity)) hAB
      _ ≤ (A * B) * (2 * (1 / 2) ^ k) :=
          mul_le_mul_of_nonneg_left hq14 hAB
      _ = 2 * (A * B) * (1 / 2) ^ k := by ring
  calc ∑ k ∈ Finset.Ico N (2 * N + 1), ((k : ℝ) + 1) * (A * B) * G ^ k *
        (k.factorial : ℝ) * ‖q⁻¹‖ ^ k
      ≤ ∑ k ∈ Finset.Ico N (2 * N + 1), 2 * (A * B) * (1 / 2) ^ k := Finset.sum_le_sum key
    _ = 2 * (A * B) * ∑ k ∈ Finset.Ico N (2 * N + 1), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (A * B) * (2 * (1 / 2) ^ N) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [geom_Ico_half N (2 * N + 1) (by omega)]
        have : (0 : ℝ) ≤ (1 / 2) ^ (2 * N + 1) := by positivity
        linarith
    _ = 4 * (A * B) * (1 / 2) ^ N := by ring

/-- A common positive lower bound for finitely many positive numbers. -/
private lemma exists_common_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i ∈ s, m ≤ f i := by
  have hS0 : 0 ≤ ∑ i ∈ s, 1 / f i :=
    Finset.sum_nonneg fun i hi => (one_div_pos.2 (hf i hi)).le
  refine ⟨1 / (1 + ∑ i ∈ s, 1 / f i), div_pos one_pos (by linarith), fun i hi => ?_⟩
  have h1 : 1 / f i ≤ ∑ j ∈ s, 1 / f j :=
    Finset.single_le_sum (f := fun j => 1 / f j)
      (fun j hj => (one_div_pos.2 (hf j hj)).le) hi
  have h2 : 1 / f i ≤ 1 + ∑ j ∈ s, 1 / f j := by linarith
  calc 1 / (1 + ∑ j ∈ s, 1 / f j) ≤ 1 / (1 / f i) :=
        one_div_le_one_div_of_le (one_div_pos.2 (hf i hi)) h2
    _ = f i := one_div_one_div _

/-- Decay monotonicity: a smaller rate gives a larger exponential. -/
private lemma exp_neg_mono {d d' : ℝ} (hdd : d ≤ d') {q : ℝ} (hq : 0 ≤ q) :
    Real.exp (-(d' * q)) ≤ Real.exp (-(d * q)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- A holomorphic function of two variables has holomorphic slices in the first variable. -/
private lemma slice_analyticOnNhd {a : ℕ} {ρ : ℝ} {room : Set (ComplexSpace a)}
    (F : ℂ → ComplexSpace a → ℂ)
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => F p.1 p.2) (Metric.ball 0 ρ ×ˢ room))
    {w : ComplexSpace a} (hw : w ∈ room) :
    AnalyticOnNhd ℂ (fun z => F z w) (Metric.ball 0 ρ) := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ => (z, w)) (Metric.ball 0 ρ) :=
    AnalyticOnNhd.prod analyticOnNhd_id analyticOnNhd_const
  exact hF.comp h1 (fun z hz => ⟨hz, hw⟩)

/-- Cauchy estimate for the Taylor coefficients at the centre of a disc. -/
private lemma coeff_norm_le_of_sphere (f : ℂ → ℂ) (ρ R0 C : ℝ) (hρ : 0 < ρ) (hρR : ρ < R0)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R0)) (hC : ∀ z : ℂ, ‖z‖ = ρ → ‖f z‖ ≤ C)
    (i : ℕ) :
    ‖iteratedDeriv i f 0 / (i.factorial : ℂ)‖ ≤ C / ρ ^ i := by
  have hcl : closure (Metric.ball (0 : ℂ) ρ) ⊆ Metric.ball 0 R0 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρR)
  have hd : DiffContOnCl ℂ f (Metric.ball 0 ρ) :=
    ⟨(hf.differentiableOn).mono (Metric.ball_subset_ball hρR.le),
      (hf.continuousOn).mono hcl⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hρ hd
    (fun z hz => hC z (mem_sphere_zero_iff_norm.1 hz))
  have hf0 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hf0]
  calc ‖iteratedDeriv i f 0‖ ≤ (i.factorial : ℝ) * C / ρ ^ i := h
    _ = C / ρ ^ i * (i.factorial : ℝ) := by ring

/-- Taylor coefficients of a product of two functions analytic at `0` (Leibniz rule). -/
private lemma coeff_mul_slice (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (α : ℕ) :
    iteratedDeriv α (fun z => f z * g z) 0 / (α.factorial : ℂ) =
      ∑ i ∈ Finset.range (α + 1), (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
        (iteratedDeriv (α - i) g 0 / ((α - i).factorial : ℂ)) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ α := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hkey : (α.choose i : ℂ) * (i.factorial : ℂ) * ((α - i).factorial : ℂ) =
      (α.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((α - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (α.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero α
  have hc : (α.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  rw [← hkey]
  field_simp

section ProductFields

variable {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- Pointwise product of the two inner quantities. -/
private def pInner (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) :
    ℝ → ℂ → ℂ → ComplexSpace a → ℂ :=
  fun R q z w => I₁.inner R q z w * I₂.inner R q z w

/-- Formal inner coefficients of the product: Cauchy product of the two formal inner series. -/
private def pFormal (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) :
    ℕ → ℂ → ComplexSpace a → ℂ :=
  fun k z w => ∑ i ∈ Finset.range (k + 1), I₁.innerFormal i z w * I₂.innerFormal (k - i) z w

/-- Infinite-anchor coefficients of the product: Cauchy product. -/
private def pInfinite (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) :
    ℕ → ℂ → ComplexSpace a → ℂ :=
  fun α q w => ∑ i ∈ Finset.range (α + 1), I₁.innerInfinite i q w * I₂.innerInfinite (α - i) q w

private lemma nat_succ_le_three_pow (k : ℕ) : (k : ℝ) + 1 ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

private lemma pInner_analytic (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (R : ℝ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => pInner I₁ I₂ R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
  (I₁.inner_analytic R).mul (I₂.inner_analytic R)

private lemma pInner_bound (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (R : ℝ) (q z : ℂ)
    (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 2 * R)
    (hz : ‖z‖ < 2 * r) (hw : w ∈ room) (hzR : ‖z‖ ^ d * R < 128 * ‖q‖) :
    ‖pInner I₁ I₂ R q z w‖ ≤ 3 * (max I₁.gevrey I₂.gevrey) ^ 2 := by
  have hM : 1 ≤ max I₁.gevrey I₂.gevrey := le_max_of_le_left I₁.one_le_gevrey
  have h1 : ‖I₁.inner R q z w‖ ≤ max I₁.gevrey I₂.gevrey :=
    (I₁.inner_bound R q z w hq hqR hz hw hzR).trans (le_max_left _ _)
  have h2 : ‖I₂.inner R q z w‖ ≤ max I₁.gevrey I₂.gevrey :=
    (I₂.inner_bound R q z w hq hqR hz hw hzR).trans (le_max_right _ _)
  show ‖I₁.inner R q z w * I₂.inner R q z w‖ ≤ _
  rw [norm_mul]
  calc ‖I₁.inner R q z w‖ * ‖I₂.inner R q z w‖
      ≤ max I₁.gevrey I₂.gevrey * max I₁.gevrey I₂.gevrey :=
        mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
    _ ≤ 3 * (max I₁.gevrey I₂.gevrey) ^ 2 := by nlinarith

private lemma pFormal_analytic (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (k : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => pFormal I₁ I₂ k p.1 p.2)
      (Metric.ball 0 (min I₁.formalRadius I₂.formalRadius) ×ˢ room) := by
  have hs1 : Metric.ball (0 : ℂ) (min I₁.formalRadius I₂.formalRadius) ×ˢ room ⊆
      Metric.ball 0 I₁.formalRadius ×ˢ room :=
    Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl
  have hs2 : Metric.ball (0 : ℂ) (min I₁.formalRadius I₂.formalRadius) ×ˢ room ⊆
      Metric.ball 0 I₂.formalRadius ×ˢ room :=
    Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) subset_rfl
  have hsum := Finset.analyticOnNhd_sum (f := fun i (p : ℂ × ComplexSpace a) =>
      I₁.innerFormal i p.1 p.2 * I₂.innerFormal (k - i) p.1 p.2) (Finset.range (k + 1))
    (fun i _ => ((I₁.innerFormal_analytic i).mono hs1).mul
      ((I₂.innerFormal_analytic (k - i)).mono hs2))
  convert hsum using 1
  ext p
  simp [Finset.sum_apply, pFormal]

private lemma pInfinite_analytic (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (α : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => pInfinite I₁ I₂ α p.1 p.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ room) := by
  have hsum := Finset.analyticOnNhd_sum (f := fun i (p : ℂ × ComplexSpace a) =>
      I₁.innerInfinite i p.1 p.2 * I₂.innerInfinite (α - i) p.1 p.2) (Finset.range (α + 1))
    (fun i _ => (I₁.innerInfinite_analytic i).mul (I₂.innerInfinite_analytic (α - i)))
  convert hsum using 1
  ext p
  simp [Finset.sum_apply, pInfinite]

private lemma pInfinite_bound (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (α : ℕ) :
    ∃ C : ℝ, ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ‖pInfinite I₁ I₂ α q w‖ ≤ C := by
  choose C₁ hC₁ using I₁.innerInfinite_bound
  choose C₂ hC₂ using I₂.innerInfinite_bound
  refine ⟨∑ i ∈ Finset.range (α + 1), max (C₁ i) 0 * max (C₂ (α - i)) 0,
    fun q w hq hw => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul ((hC₁ i q w hq hw).trans (le_max_left _ _))
    ((hC₂ (α - i) q w hq hw).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma pInner_anchor (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) :
    ∃ c A P : ℝ, 0 < c ∧ 0 < A ∧ 0 < P ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖pInner I₁ I₂ R q z w - pInner I₁ I₂ R' q z w‖ ≤
            A * (1 + R) ^ P * Real.exp (-c * R) := by
  obtain ⟨c₁, A₁, P₁, hc₁, hA₁, hP₁, h₁⟩ := I₁.inner_anchor
  obtain ⟨c₂, A₂, P₂, hc₂, hA₂, hP₂, h₂⟩ := I₂.inner_anchor
  have hM : 1 ≤ max I₁.gevrey I₂.gevrey := le_max_of_le_left I₁.one_le_gevrey
  have hM0 : 0 ≤ max I₁.gevrey I₂.gevrey := by linarith
  refine ⟨min c₁ c₂, max I₁.gevrey I₂.gevrey * A₁ + max I₁.gevrey I₂.gevrey * A₂,
    max P₁ P₂, lt_min hc₁ hc₂, by nlinarith, lt_max_of_lt_left hP₁, ?_⟩
  intro R R' q z w hR1 hRR' hR'R hq hqR hz hw hzR
  have hR0 : 0 ≤ R := by linarith
  have hzR' : ‖z‖ ^ d * R < 128 * ‖q‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (pow_nonneg (norm_nonneg _) d)) hzR
  have hqR' : ‖q‖ < 2 * R' := by linarith
  have ha1 : ‖I₁.inner R q z w‖ ≤ max I₁.gevrey I₂.gevrey :=
    (I₁.inner_bound R q z w hq hqR hz hw hzR').trans (le_max_left _ _)
  have hb2 : ‖I₂.inner R' q z w‖ ≤ max I₁.gevrey I₂.gevrey :=
    (I₂.inner_bound R' q z w hq hqR' hz hw hzR).trans (le_max_right _ _)
  have hd₁ := h₁ R R' q z w hR1 hRR' hR'R hq hqR hz hw hzR
  have hd₂ := h₂ R R' q z w hR1 hRR' hR'R hq hqR hz hw hzR
  have key : pInner I₁ I₂ R q z w - pInner I₁ I₂ R' q z w =
      I₁.inner R q z w * (I₂.inner R q z w - I₂.inner R' q z w) +
        I₂.inner R' q z w * (I₁.inner R q z w - I₁.inner R' q z w) := by
    unfold pInner; ring
  set M := max I₁.gevrey I₂.gevrey with hMdef
  set X := (1 + R) ^ (max P₁ P₂) with hX
  set E := Real.exp (-min c₁ c₂ * R) with hE
  have hXi₁ : (1 + R) ^ P₁ ≤ X :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hXi₂ : (1 + R) ^ P₂ ≤ X :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hEi₁ : Real.exp (-c₁ * R) ≤ E :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])
  have hEi₂ : Real.exp (-c₂ * R) ≤ E :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])
  have hX0 : 0 ≤ X := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hXi₁0 : 0 ≤ (1 + R) ^ P₁ := by positivity
  have hXi₂0 : 0 ≤ (1 + R) ^ P₂ := by positivity
  rw [key]
  calc ‖I₁.inner R q z w * (I₂.inner R q z w - I₂.inner R' q z w) +
        I₂.inner R' q z w * (I₁.inner R q z w - I₁.inner R' q z w)‖
      ≤ ‖I₁.inner R q z w * (I₂.inner R q z w - I₂.inner R' q z w)‖ +
          ‖I₂.inner R' q z w * (I₁.inner R q z w - I₁.inner R' q z w)‖ := norm_add_le _ _
    _ = ‖I₁.inner R q z w‖ * ‖I₂.inner R q z w - I₂.inner R' q z w‖ +
          ‖I₂.inner R' q z w‖ * ‖I₁.inner R q z w - I₁.inner R' q z w‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ M * (A₂ * (1 + R) ^ P₂ * Real.exp (-c₂ * R)) +
          M * (A₁ * (1 + R) ^ P₁ * Real.exp (-c₁ * R)) :=
        add_le_add (mul_le_mul ha1 hd₂ (norm_nonneg _) hM0)
          (mul_le_mul hb2 hd₁ (norm_nonneg _) hM0)
    _ ≤ M * (A₂ * X * E) + M * (A₁ * X * E) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ hM0
          exact mul_le_mul (mul_le_mul_of_nonneg_left hXi₂ hA₂.le) hEi₂ (Real.exp_pos _).le
            (by positivity)
        · apply mul_le_mul_of_nonneg_left _ hM0
          exact mul_le_mul (mul_le_mul_of_nonneg_left hXi₁ hA₁.le) hEi₁ (Real.exp_pos _).le
            (by positivity)
    _ = (M * A₁ + M * A₂) * X * E := by ring

/-- Bound on the formal coefficients of the product: Cauchy product of the two bounded series. -/
private lemma pFormal_bound (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (k : ℕ) (z : ℂ)
    (w : ComplexSpace a) (hz : ‖z‖ < min I₁.formalRadius I₂.formalRadius) (hw : w ∈ room) :
    ‖pFormal I₁ I₂ k z w‖ ≤ (3 * (max I₁.gevrey I₂.gevrey) ^ 2) ^ (k + 1) * (k.factorial : ℝ) := by
  have hM : 1 ≤ max I₁.gevrey I₂.gevrey := le_max_of_le_left I₁.one_le_gevrey
  have hM0 : 0 ≤ max I₁.gevrey I₂.gevrey := by linarith
  have hz1 : ‖z‖ < I₁.formalRadius := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : ‖z‖ < I₂.formalRadius := lt_of_lt_of_le hz (min_le_right _ _)
  have hterm : ∀ i ∈ Finset.range (k + 1), ‖I₁.innerFormal i z w * I₂.innerFormal (k - i) z w‖ ≤
      (max I₁.gevrey I₂.gevrey) ^ (k + 2) * (k.factorial : ℝ) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖I₁.innerFormal i z w‖ ≤ (max I₁.gevrey I₂.gevrey) ^ (i + 1) * (i.factorial : ℝ) := by
      refine (I₁.innerFormal_bound i z w hz1 hw).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [I₁.one_le_gevrey]) (le_max_left _ _) _) (Nat.cast_nonneg _)
    have h2 : ‖I₂.innerFormal (k - i) z w‖ ≤
        (max I₁.gevrey I₂.gevrey) ^ (k - i + 1) * ((k - i).factorial : ℝ) := by
      refine (I₂.innerFormal_bound (k - i) z w hz2 hw).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [I₂.one_le_gevrey]) (le_max_right _ _) _) (Nat.cast_nonneg _)
    have hfac : (i.factorial : ℝ) * ((k - i).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos k)
        (Nat.factorial_mul_factorial_dvd_factorial hik)
    have hpow : (max I₁.gevrey I₂.gevrey) ^ (i + 1) * (max I₁.gevrey I₂.gevrey) ^ (k - i + 1) =
        (max I₁.gevrey I₂.gevrey) ^ (k + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [norm_mul]
    calc ‖I₁.innerFormal i z w‖ * ‖I₂.innerFormal (k - i) z w‖
        ≤ ((max I₁.gevrey I₂.gevrey) ^ (i + 1) * (i.factorial : ℝ)) *
            ((max I₁.gevrey I₂.gevrey) ^ (k - i + 1) * ((k - i).factorial : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (pow_nonneg hM0 _) (Nat.cast_nonneg _))
      _ = (max I₁.gevrey I₂.gevrey) ^ (k + 2) *
            ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) := by
          rw [← hpow]; ring
      _ ≤ (max I₁.gevrey I₂.gevrey) ^ (k + 2) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg hM0 _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  have h3 : (k : ℝ) + 1 ≤ 3 ^ (k + 1) :=
    (nat_succ_le_three_pow k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h4 : (max I₁.gevrey I₂.gevrey) ^ (k + 2) ≤ (max I₁.gevrey I₂.gevrey) ^ (2 * k + 2) :=
    pow_le_pow_right₀ hM (by omega)
  have h5 : ((k : ℝ) + 1) * (max I₁.gevrey I₂.gevrey) ^ (k + 2) ≤
      3 ^ (k + 1) * (max I₁.gevrey I₂.gevrey) ^ (2 * k + 2) :=
    mul_le_mul h3 h4 (pow_nonneg hM0 _) (by positivity)
  have h6 : (3 * (max I₁.gevrey I₂.gevrey) ^ 2) ^ (k + 1) =
      3 ^ (k + 1) * (max I₁.gevrey I₂.gevrey) ^ (2 * k + 2) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h6]
  have h7 : ((k + 1 : ℕ) : ℝ) * ((max I₁.gevrey I₂.gevrey) ^ (k + 2) * (k.factorial : ℝ)) =
      (((k : ℝ) + 1) * (max I₁.gevrey I₂.gevrey) ^ (k + 2)) * (k.factorial : ℝ) := by
    push_cast; ring
  rw [h7]
  exact mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)

/-- Expansion at the infinite anchor: the product of the two truncated expansions. -/
private lemma pInner_infinite (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (hr : 0 < r)
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room →
      ‖z‖ ^ d * R < 128 * ‖q‖ →
        ‖pInner I₁ I₂ R q z w - ∑ α ∈ Finset.range N, pInfinite I₁ I₂ α q w * z ^ α‖ ≤
          C * (‖z‖ ^ N + R⁻¹ ^ N) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := I₁.inner_infinite N
  obtain ⟨C₂, hC₂pos, hC₂⟩ := I₂.inner_infinite N
  choose D₁ hD₁ using I₁.innerInfinite_bound
  choose D₂ hD₂ using I₂.innerInfinite_bound
  have hM : 1 ≤ max I₁.gevrey I₂.gevrey := le_max_of_le_left I₁.one_le_gevrey
  have hM0 : 0 ≤ max I₁.gevrey I₂.gevrey := by linarith
  have hρ1 : 1 ≤ max 1 r := le_max_left _ _
  have hρ0 : 0 ≤ max 1 r := by linarith
  have hΔ₁0 : 0 ≤ ∑ i ∈ Finset.range N, max (D₁ i) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have hΔ₂0 : 0 ≤ ∑ i ∈ Finset.range N, max (D₂ i) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have hΔ₁ : ∀ i < N, ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper →
      w ∈ room → ‖I₁.innerInfinite i q w‖ ≤ ∑ j ∈ Finset.range N, max (D₁ j) 0 := by
    intro i hi q w hq hw
    have h1 : D₁ i ≤ max (D₁ i) 0 := le_max_left _ _
    have h2 : max (D₁ i) 0 ≤ ∑ j ∈ Finset.range N, max (D₁ j) 0 :=
      Finset.single_le_sum (f := fun j => max (D₁ j) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_range.2 hi)
    exact (hD₁ i q w hq hw).trans (h1.trans h2)
  have hΔ₂ : ∀ i < N, ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper →
      w ∈ room → ‖I₂.innerInfinite i q w‖ ≤ ∑ j ∈ Finset.range N, max (D₂ j) 0 := by
    intro i hi q w hq hw
    have h1 : D₂ i ≤ max (D₂ i) 0 := le_max_left _ _
    have h2 : max (D₂ i) 0 ≤ ∑ j ∈ Finset.range N, max (D₂ j) 0 :=
      Finset.single_le_sum (f := fun j => max (D₂ j) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_range.2 hi)
    exact (hD₂ i q w hq hw).trans (h1.trans h2)
  set Δ₁ : ℝ := ∑ i ∈ Finset.range N, max (D₁ i) 0 with hΔ₁def
  set Δ₂ : ℝ := ∑ i ∈ Finset.range N, max (D₂ i) 0 with hΔ₂def
  set ρ : ℝ := max 1 r with hρdef
  set K₁ : ℝ := (N : ℝ) * Δ₁ * ρ ^ N with hK₁
  set K : ℝ := ∑ k ∈ Finset.Ico N (2 * N + 1),
      ((k : ℝ) + 1) * (Δ₁ * Δ₂) * (1 : ℝ) ^ k * (k.factorial : ℝ) * ρ ^ N with hK
  have hK₁0 : 0 ≤ K₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ₁0) (pow_nonneg hρ0 _)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hΔ₁0 hΔ₂0))
      (pow_nonneg zero_le_one _)) (Nat.cast_nonneg _)) (pow_nonneg hρ0 _)
  refine ⟨C₁ * max I₁.gevrey I₂.gevrey + K₁ * C₂ + K + 1, ?_, ?_⟩
  · have h1 := mul_nonneg hC₁pos.le hM0
    have h2 := mul_nonneg hK₁0 hC₂pos.le
    linarith
  intro R q z w hq hqR hz hw hzR
  have hR : 0 < R := by have := norm_nonneg q; linarith
  have hz2 : ‖z‖ < 2 * r := by linarith
  have hzρ : ‖z‖ ≤ max 1 r := hz.le.trans (le_max_right _ _)
  have hEnn : 0 ≤ ‖z‖ ^ N + R⁻¹ ^ N :=
    add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (inv_nonneg.2 hR.le) _)
  have hI₂ : ‖I₂.inner R q z w‖ ≤ max I₁.gevrey I₂.gevrey :=
    (I₂.inner_bound R q z w hq hqR hz2 hw hzR).trans (le_max_right _ _)
  have hT₁ : ‖∑ α ∈ Finset.range N, I₁.innerInfinite α q w * z ^ α‖ ≤ K₁ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α ∈ Finset.range N, ‖I₁.innerInfinite α q w * z ^ α‖
        ≤ ∑ α ∈ Finset.range N, Δ₁ * ρ ^ N := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hαN : α ≤ N := (Finset.mem_range.1 hα).le
          rw [norm_mul, norm_pow]
          exact mul_le_mul (hΔ₁ α (Finset.mem_range.1 hα) q w hq hw)
            ((pow_le_pow_left₀ (norm_nonneg _) hzρ α).trans (pow_le_pow_right₀ hρ1 hαN))
            (pow_nonneg (norm_nonneg _) _) hΔ₁0
      _ = K₁ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hK₁]
          ring
  have hT₂ := hC₂ R q z w hq hqR hz hw hzR
  have hT₁' := hC₁ R q z w hq hqR hz hw hzR
  have htail : ‖∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
      (if i < N then I₁.innerInfinite i q w else 0) *
        (if k - i < N then I₂.innerInfinite (k - i) q w else 0)) * z ^ k‖ ≤
      K * ‖z‖ ^ N := by
    have hf1 : ∀ i : ℕ, (1 : ℝ) ≤ (i.factorial : ℝ) := fun i => by
      exact_mod_cast Nat.factorial_pos i
    have hT := truncTail_factorial_bound (fun i => I₁.innerInfinite i q w)
      (fun j => I₂.innerInfinite j q w) Δ₁ Δ₂ 1 N hΔ₁0 hΔ₂0 zero_le_one
      (fun i hi => by
        show ‖I₁.innerInfinite i q w‖ ≤ Δ₁ * 1 ^ i * (i.factorial : ℝ)
        rw [one_pow, mul_one]
        exact (hΔ₁ i hi q w hq hw).trans (le_mul_of_one_le_right hΔ₁0 (hf1 i)))
      (fun j hj => by
        show ‖I₂.innerInfinite j q w‖ ≤ Δ₂ * 1 ^ j * (j.factorial : ℝ)
        rw [one_pow, mul_one]
        exact (hΔ₂ j hj q w hq hw).trans (le_mul_of_one_le_right hΔ₂0 (hf1 j))) z
    refine hT.trans ?_
    calc ∑ k ∈ Finset.Ico N (2 * N + 1), ((k : ℝ) + 1) * (Δ₁ * Δ₂) * (1 : ℝ) ^ k *
          (k.factorial : ℝ) * ‖z‖ ^ k
        ≤ ∑ k ∈ Finset.Ico N (2 * N + 1), ((k : ℝ) + 1) * (Δ₁ * Δ₂) * (1 : ℝ) ^ k *
          (k.factorial : ℝ) * (‖z‖ ^ N * ρ ^ N) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_Ico.1 hk
          have hpow : ‖z‖ ^ k ≤ ‖z‖ ^ N * ρ ^ N := by
            have e : ‖z‖ ^ k = ‖z‖ ^ N * ‖z‖ ^ (k - N) := by
              rw [← pow_add]; congr 1; omega
            rw [e]
            exact mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (norm_nonneg z) hzρ _).trans (pow_le_pow_right₀ hρ1 (by omega)))
              (pow_nonneg (norm_nonneg z) N)
          have ht : 0 ≤ ((k : ℝ) + 1) * (Δ₁ * Δ₂) * (1 : ℝ) ^ k * (k.factorial : ℝ) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hΔ₁0 hΔ₂0))
              (pow_nonneg zero_le_one _)) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hpow ht
      _ = K * ‖z‖ ^ N := by
          conv_rhs => rw [hK, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
  have hTC := truncCauchy_eq (fun i => I₁.innerInfinite i q w)
    (fun j => I₂.innerInfinite j q w) z N
  beta_reduce at hTC
  have hS : (∑ α ∈ Finset.range N, pInfinite I₁ I₂ α q w * z ^ α) =
      ∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), I₁.innerInfinite i q w *
        I₂.innerInfinite (k - i) q w) * z ^ k := rfl
  have hdec : pInner I₁ I₂ R q z w - ∑ α ∈ Finset.range N, pInfinite I₁ I₂ α q w * z ^ α =
      (I₁.inner R q z w - ∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i) *
          I₂.inner R q z w +
        (∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i) *
          (I₂.inner R q z w - ∑ i ∈ Finset.range N, I₂.innerInfinite i q w * z ^ i) +
        ∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
          (if i < N then I₁.innerInfinite i q w else 0) *
            (if k - i < N then I₂.innerInfinite (k - i) q w else 0)) * z ^ k := by
    rw [hS]
    unfold pInner
    linear_combination hTC
  rw [hdec]
  have hEnn' : 0 ≤ ‖z‖ ^ N + R⁻¹ ^ N := hEnn
  have hzE : ‖z‖ ^ N ≤ ‖z‖ ^ N + R⁻¹ ^ N := le_add_of_nonneg_right (pow_nonneg (inv_nonneg.2 hR.le) _)
  calc ‖(I₁.inner R q z w - ∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i) *
          I₂.inner R q z w +
        (∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i) *
          (I₂.inner R q z w - ∑ i ∈ Finset.range N, I₂.innerInfinite i q w * z ^ i) +
        ∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
          (if i < N then I₁.innerInfinite i q w else 0) *
            (if k - i < N then I₂.innerInfinite (k - i) q w else 0)) * z ^ k‖
      ≤ ‖(I₁.inner R q z w - ∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i) *
          I₂.inner R q z w‖ +
        ‖(∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i) *
          (I₂.inner R q z w - ∑ i ∈ Finset.range N, I₂.innerInfinite i q w * z ^ i)‖ +
        ‖∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
          (if i < N then I₁.innerInfinite i q w else 0) *
            (if k - i < N then I₂.innerInfinite (k - i) q w else 0)) * z ^ k‖ :=
        norm_add₃_le
    _ = ‖I₁.inner R q z w - ∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i‖ *
            ‖I₂.inner R q z w‖ +
          ‖∑ i ∈ Finset.range N, I₁.innerInfinite i q w * z ^ i‖ *
            ‖I₂.inner R q z w - ∑ i ∈ Finset.range N, I₂.innerInfinite i q w * z ^ i‖ +
          ‖∑ k ∈ Finset.Ico N (2 * N + 1), (∑ i ∈ Finset.range (k + 1),
            (if i < N then I₁.innerInfinite i q w else 0) *
              (if k - i < N then I₂.innerInfinite (k - i) q w else 0)) * z ^ k‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (C₁ * (‖z‖ ^ N + R⁻¹ ^ N)) * max I₁.gevrey I₂.gevrey +
          K₁ * (C₂ * (‖z‖ ^ N + R⁻¹ ^ N)) + K * (‖z‖ ^ N + R⁻¹ ^ N) := by
        have hA := hC₁ R q z w hq hqR hz hw hzR
        have hB := hC₂ R q z w hq hqR hz hw hzR
        refine add_le_add (add_le_add (mul_le_mul hA hI₂ (norm_nonneg _) ?_)
          (mul_le_mul hT₁ hB (norm_nonneg _) hK₁0)) ?_
        · exact mul_nonneg hC₁pos.le hEnn'
        · exact htail.trans (mul_le_mul_of_nonneg_left hzE hK0)
    _ ≤ (C₁ * max I₁.gevrey I₂.gevrey + K₁ * C₂ + K + 1) * (‖z‖ ^ N + R⁻¹ ^ N) := by
        nlinarith [hEnn']

/-- Splitting a product of two sums: `x y - T = (x - s) y + s (y - t) + tl` whenever `s t = T + tl`. -/
private lemma alg_split (x y s t T tl : ℂ) (h : s * t = T + tl) :
    x * y - T = (x - s) * y + s * (y - t) + tl := by
  linear_combination h

/-- A single formal coefficient of a factor, bounded by the common constant `M`. -/
private lemma factor_formal_le (I : SlowChargeInner d r θ₀ α₀ room upper) (M : ℝ)
    (hgM : I.gevrey ≤ M) (i : ℕ) (z : ℂ) (w : ComplexSpace a) (hz : ‖z‖ < I.formalRadius)
    (hw : w ∈ room) : ‖I.innerFormal i z w‖ ≤ M * M ^ i * (i.factorial : ℝ) := by
  have g0 : 0 ≤ I.gevrey := by linarith [I.one_le_gevrey]
  refine (I.innerFormal_bound i z w hz hw).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc I.gevrey ^ (i + 1) = I.gevrey * I.gevrey ^ i := by ring
    _ ≤ M * M ^ i := mul_le_mul hgM (pow_le_pow_left₀ g0 hgM i) (pow_nonneg g0 i) (le_trans g0 hgM)

/-- Formal expansion of the product: the truncations of the two factors multiply to the
truncation of the product, up to an exponentially small error. -/
private lemma pInner_formal (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
      ‖z‖ ^ d * R < 128 * ‖q‖ →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖pInner I₁ I₂ R q z w - ∑ k ∈ Finset.range J, pFormal I₁ I₂ k z w * q⁻¹ ^ k‖ ≤
          constant * Real.exp (-(decay * ‖q‖)) := by
  obtain ⟨P₁, hP₁pos, hP₁⟩ := I₁.inner_formal
  obtain ⟨P₂, hP₂pos, hP₂⟩ := I₂.inner_formal
  set M : ℝ := max I₁.gevrey I₂.gevrey with hMdef
  have hM : 1 ≤ M := le_max_of_le_left I₁.one_le_gevrey
  have hM0 : 0 ≤ M := by linarith
  have hM8 : 0 < 1 / (8 * M) := div_pos one_pos (by linarith)
  refine ⟨min P₁ (min P₂ (1 / (8 * M))), lt_min hP₁pos (lt_min hP₂pos hM8), ?_⟩
  intro p hp hpP
  have hpP1 : p ≤ P₁ := hpP.trans (min_le_left _ _)
  have hpP2 : p ≤ P₂ := hpP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp8 : p ≤ 1 / (8 * M) := hpP.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp8' : p * (8 * M) ≤ 1 := (le_div_iff₀ (by linarith)).1 hp8
  obtain ⟨d₁, C₁, hd₁, hC₁, h₁⟩ := hP₁ p hp hpP1
  obtain ⟨d₂, C₂, hd₂, hC₂, h₂⟩ := hP₂ p hp hpP2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set dT : ℝ := p * Real.log 2 / 2 with hdT
  have hdT0 : 0 < dT := div_pos (mul_pos hp hlog) two_pos
  set dm : ℝ := min d₁ (min d₂ dT) with hdm
  have hdm0 : 0 < dm := lt_min hd₁ (lt_min hd₂ hdT0)
  refine ⟨dm, C₁ * M + (M + C₁) * C₂ + 4 * M ^ 2 + 3 * M ^ 2, hdm0, ?_, ?_⟩
  · have h1 := mul_nonneg hC₁.le hM0
    have h2 := mul_nonneg (add_nonneg hM0 hC₁.le) hC₂.le
    have h3 : 0 < M ^ 2 := pow_pos (by linarith) 2
    linarith
  intro R q z w hq hqR hz hw hzR J hJ1 hJ2
  have hIb₂ : ‖I₂.inner R q z w‖ ≤ M :=
    (I₂.inner_bound R q z w hq hqR hz hw hzR).trans (le_max_right _ _)
  have hIb₁ : ‖I₁.inner R q z w‖ ≤ M :=
    (I₁.inner_bound R q z w hq hqR hz hw hzR).trans (le_max_left _ _)
  rcases (norm_nonneg q).eq_or_lt with hq0 | hqpos
  · -- `q = 0`: no truncation terms, the product is bounded by `3 M^2`.
    have hq0' : ‖q‖ = 0 := hq0.symm
    have hJ0 : J = 0 := by
      have hle : (J : ℝ) ≤ 0 := by simpa [hq0'] using hJ2
      exact Nat.cast_eq_zero.1 (le_antisymm hle (Nat.cast_nonneg J))
    subst hJ0
    have hb := pInner_bound I₁ I₂ R q z w hq hqR hz hw hzR
    have hC0 : 0 ≤ C₁ * M + (M + C₁) * C₂ := by
      have h1 := mul_nonneg hC₁.le hM0
      have h2 := mul_nonneg (add_nonneg hM0 hC₁.le) hC₂.le
      linarith
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, hq0', mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    nlinarith [sq_nonneg M]
  · -- `q ≠ 0`: the factor errors, and the tail of the Cauchy product.
    have hA := h₁ R q z w hq hqR hz hw hzR J hJ1 hJ2
    have hB := h₂ R q z w hq hqR hz hw hzR J hJ1 hJ2
    set E : ℝ := Real.exp (-(dm * ‖q‖)) with hE
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hE1 : Real.exp (-(d₁ * ‖q‖)) ≤ E :=
      exp_neg_mono (min_le_left _ _) (norm_nonneg q)
    have hE2 : Real.exp (-(d₂ * ‖q‖)) ≤ E :=
      exp_neg_mono ((min_le_right _ _).trans (min_le_left _ _)) (norm_nonneg q)
    have hE3 : Real.exp (-(dT * ‖q‖)) ≤ E :=
      exp_neg_mono ((min_le_right _ _).trans (min_le_right _ _)) (norm_nonneg q)
    have hexp₁ : Real.exp (-(d₁ * ‖q‖)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hd₁.le (norm_nonneg q)))
    -- bound on the first truncation S₁
    have hS1 : ‖∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k‖ ≤ M + C₁ := by
      calc ‖∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k‖
          = ‖I₁.inner R q z w - (I₁.inner R q z w -
              ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖I₁.inner R q z w‖ + ‖I₁.inner R q z w -
              ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k‖ := norm_sub_le _ _
        _ ≤ M + C₁ := add_le_add hIb₁
            (hA.trans (mul_le_of_le_one_right hC₁.le hexp₁))
    -- bound on the tail of the Cauchy product
    have hTC := truncCauchy_eq (fun i => I₁.innerFormal i z w)
      (fun j => I₂.innerFormal j z w) q⁻¹ J
    beta_reduce at hTC
    have hz1 : ‖z‖ < I₁.formalRadius := by linarith [I₁.formalRadius_gt, norm_nonneg z]
    have hz2 : ‖z‖ < I₂.formalRadius := by linarith [I₂.formalRadius_gt, norm_nonneg z]
    have hT := truncTail_factorial_bound (fun i => I₁.innerFormal i z w)
      (fun j => I₂.innerFormal j z w) M M M J hM0 hM0 hM0
      (fun i _ => factor_formal_le I₁ M (le_max_left _ _) i z w hz1 hw)
      (fun j _ => factor_formal_le I₂ M (le_max_right _ _) j z w hz2 hw) q⁻¹
    beta_reduce at hT
    have hpG : 2 * p * M ≤ 1 / 4 := by nlinarith [hp8']
    have hgeom := truncTail_geom_bound M M M p hM0 hM0 hM hp hpG J q hqpos hJ2
    have hdecay : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(dT * ‖q‖)) := by
      have key : Real.exp ((J : ℝ) * Real.log (1 / 2)) = (1 / 2 : ℝ) ^ J := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [← key, hl]
      apply Real.exp_le_exp.2
      nlinarith [hJ1, hlog]
    have hTailB : ‖∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
        (if i < J then I₁.innerFormal i z w else 0) *
          (if k - i < J then I₂.innerFormal (k - i) z w else 0)) * q⁻¹ ^ k‖ ≤
        4 * (M * M) * E := by
      refine hT.trans (hgeom.trans ?_)
      have h4 : 4 * (M * M) * (1 / 2 : ℝ) ^ J ≤ 4 * (M * M) * E :=
        mul_le_mul_of_nonneg_left (hdecay.trans hE3)
          (by have := mul_nonneg hM0 hM0; linarith)
      exact h4
    have hTC' : (∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
        (∑ k ∈ Finset.range J, I₂.innerFormal k z w * q⁻¹ ^ k) =
        (∑ k ∈ Finset.range J, pFormal I₁ I₂ k z w * q⁻¹ ^ k) +
        ∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
          (if i < J then I₁.innerFormal i z w else 0) *
            (if k - i < J then I₂.innerFormal (k - i) z w else 0)) * q⁻¹ ^ k := by
      unfold pFormal
      exact hTC
    have hdec : pInner I₁ I₂ R q z w - ∑ k ∈ Finset.range J, pFormal I₁ I₂ k z w * q⁻¹ ^ k =
        (I₁.inner R q z w - ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
            I₂.inner R q z w +
          (∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
            (I₂.inner R q z w - ∑ k ∈ Finset.range J, I₂.innerFormal k z w * q⁻¹ ^ k) +
          ∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
            (if i < J then I₁.innerFormal i z w else 0) *
              (if k - i < J then I₂.innerFormal (k - i) z w else 0)) * q⁻¹ ^ k :=
      alg_split _ _ _ _ _ _ hTC'
    rw [hdec]
    calc ‖(I₁.inner R q z w - ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
            I₂.inner R q z w +
          (∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
            (I₂.inner R q z w - ∑ k ∈ Finset.range J, I₂.innerFormal k z w * q⁻¹ ^ k) +
          ∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
            (if i < J then I₁.innerFormal i z w else 0) *
              (if k - i < J then I₂.innerFormal (k - i) z w else 0)) * q⁻¹ ^ k‖
        ≤ ‖(I₁.inner R q z w - ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
            I₂.inner R q z w‖ +
          ‖(∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k) *
            (I₂.inner R q z w - ∑ k ∈ Finset.range J, I₂.innerFormal k z w * q⁻¹ ^ k)‖ +
          ‖∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
            (if i < J then I₁.innerFormal i z w else 0) *
              (if k - i < J then I₂.innerFormal (k - i) z w else 0)) * q⁻¹ ^ k‖ :=
        norm_add₃_le
      _ = ‖I₁.inner R q z w - ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k‖ *
            ‖I₂.inner R q z w‖ +
          ‖∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k‖ *
            ‖I₂.inner R q z w - ∑ k ∈ Finset.range J, I₂.innerFormal k z w * q⁻¹ ^ k‖ +
          ‖∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
            (if i < J then I₁.innerFormal i z w else 0) *
              (if k - i < J then I₂.innerFormal (k - i) z w else 0)) * q⁻¹ ^ k‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ (C₁ * E) * M + (M + C₁) * (C₂ * E) + 4 * (M * M) * E := by
        have hA' : ‖I₁.inner R q z w - ∑ k ∈ Finset.range J, I₁.innerFormal k z w * q⁻¹ ^ k‖ ≤
            C₁ * E := hA.trans (mul_le_mul_of_nonneg_left hE1 hC₁.le)
        have hB' : ‖I₂.inner R q z w - ∑ k ∈ Finset.range J, I₂.innerFormal k z w * q⁻¹ ^ k‖ ≤
            C₂ * E := hB.trans (mul_le_mul_of_nonneg_left hE2 hC₂.le)
        refine add_le_add (add_le_add ?_ ?_) hTailB
        · exact mul_le_mul hA' hIb₂ (norm_nonneg _) (mul_nonneg hC₁.le hE0)
        · exact mul_le_mul hS1 hB' (norm_nonneg _) (add_nonneg hM0 hC₁.le)
      _ ≤ (C₁ * M + (M + C₁) * C₂ + 4 * M ^ 2 + 3 * M ^ 2) * E := by
        have key : (C₁ * M + (M + C₁) * C₂ + 4 * M ^ 2 + 3 * M ^ 2) * E =
            (C₁ * E) * M + (M + C₁) * (C₂ * E) + 4 * (M * M) * E + 3 * M ^ 2 * E := by ring
        rw [key]
        have h3 : 0 ≤ 3 * M ^ 2 * E := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hE0
        linarith [h3]

/-- Generic estimate for `x y - T = (x - s) y + s (y - t) + tl`. -/
private lemma split_bound (x y s t T tl : ℂ) (h : s * t = T + tl) (Cx DY Ds Cy Tl : ℝ)
    (hx : ‖x - s‖ ≤ Cx) (hy : ‖y‖ ≤ DY) (hs : ‖s‖ ≤ Ds) (hyt : ‖y - t‖ ≤ Cy)
    (htl : ‖tl‖ ≤ Tl) (hCx : 0 ≤ Cx) (hDY : 0 ≤ DY) (hDs : 0 ≤ Ds) (hCy : 0 ≤ Cy) :
    ‖x * y - T‖ ≤ Cx * DY + Ds * Cy + Tl := by
  rw [alg_split x y s t T tl h]
  refine (norm_add₃_le).trans ?_
  have h1 : ‖(x - s) * y‖ ≤ Cx * DY := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) hCx
  have h2 : ‖s * (y - t)‖ ≤ Ds * Cy := by
    rw [norm_mul]; exact mul_le_mul hs hyt (norm_nonneg _) hDs
  linarith

/-- Taylor coefficients of one factor's formal series, bounded through a Cauchy estimate. -/
private lemma factor_coeff_bound (I : SlowChargeInner d r θ₀ α₀ room upper) (M ρ : ℝ)
    (hgM : I.gevrey ≤ M) (hρ : 0 < ρ) (hρR : ρ < I.formalRadius) (j i : ℕ) (w : ComplexSpace a)
    (hw : w ∈ room) :
    ‖iteratedDeriv i (fun z => I.innerFormal j z w) 0 / (i.factorial : ℂ)‖ ≤
      (M / ρ ^ i) * M ^ j * (j.factorial : ℝ) := by
  have hcl := coeff_norm_le_of_sphere (fun z => I.innerFormal j z w) ρ I.formalRadius
    (M * M ^ j * (j.factorial : ℝ)) hρ hρR
    (slice_analyticOnNhd (fun z w => I.innerFormal j z w) (I.innerFormal_analytic j) hw)
    (fun z hz => factor_formal_le I M hgM j z w (by rw [hz]; exact hρR) hw) i
  calc ‖iteratedDeriv i (fun z => I.innerFormal j z w) 0 / (i.factorial : ℂ)‖
      ≤ M * M ^ j * (j.factorial : ℝ) / ρ ^ i := hcl
    _ = (M / ρ ^ i) * M ^ j * (j.factorial : ℝ) := by ring

/-- Analyticity of one factor's formal coefficient at the centre. -/
private lemma factor_formal_analyticAt (I : SlowChargeInner d r θ₀ α₀ room upper) (hr : 0 < r)
    (j : ℕ) (w : ComplexSpace a) (hw : w ∈ room) :
    AnalyticAt ℂ (fun z => I.innerFormal j z w) 0 :=
  slice_analyticOnNhd (fun z w => I.innerFormal j z w) (I.innerFormal_analytic j) hw 0
    (Metric.mem_ball_self (by linarith [I.formalRadius_gt]))

/-- Taylor coefficient of the formal product, as a double sum over the factors' coefficients. -/
private lemma pFormal_coeff_eq (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (hr : 0 < r)
    (w : ComplexSpace a) (hw : w ∈ room) (α k : ℕ) :
    iteratedDeriv α (fun z => pFormal I₁ I₂ k z w) 0 / (α.factorial : ℂ) =
      ∑ i ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (k + 1),
        (iteratedDeriv i (fun z => I₁.innerFormal j z w) 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (α - i) (fun z => I₂.innerFormal (k - j) z w) 0 /
            ((α - i).factorial : ℂ)) := by
  have hsum := iteratedDeriv_fun_sum (𝕜 := ℂ)
    (f := fun j z => I₁.innerFormal j z w * I₂.innerFormal (k - j) z w)
    (I := Finset.range (k + 1)) (x := 0) (n := α)
    (fun j _ => ((factor_formal_analyticAt I₁ hr j w hw).mul
      (factor_formal_analyticAt I₂ hr (k - j) w hw)).contDiffAt)
  unfold pFormal
  beta_reduce at hsum
  rw [hsum, Finset.sum_div, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact coeff_mul_slice (fun z => I₁.innerFormal j z w) (fun z => I₂.innerFormal (k - j) z w)
    (factor_formal_analyticAt I₁ hr j w hw) (factor_formal_analyticAt I₂ hr (k - j) w hw) α

/-- Taylor coefficient of order `i` of the `j`-th formal coefficient of one factor at `w`. -/
private def cF (I : SlowChargeInner d r θ₀ α₀ room upper) (w : ComplexSpace a) (j i : ℕ) : ℂ :=
  iteratedDeriv i (fun z => I.innerFormal j z w) 0 / (i.factorial : ℂ)

/-- Exponential decay of `(1/2)^J` in the variable `‖q‖`, under the proportion constraint. -/
private lemma half_pow_le_exp (p : ℝ) (hp : 0 < p) (q : ℂ) (J : ℕ)
    (hJ : p * ‖q‖ ≤ 2 * (J : ℝ)) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-((p * Real.log 2 / 2) * ‖q‖)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : Real.exp ((J : ℝ) * Real.log (1 / 2)) = (1 / 2 : ℝ) ^ J := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [← key, hl]
  apply Real.exp_le_exp.2
  nlinarith [hJ, hlog, norm_nonneg q]

/-- Tail of the truncated Cauchy product of two coefficient families, under the proportion
constraint `2 p M ≤ 1/4`: it is at most `4 A B (1/2)^J`. -/
private lemma tail_small (a b : ℕ → ℂ) (A B M p : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hp : 0 < p) (hpM : 2 * p * M ≤ 1 / 4) (J : ℕ) (q : ℂ) (hq : 0 < ‖q‖)
    (hJ : (J : ℝ) ≤ p * ‖q‖) (ha : ∀ i, i < J → ‖a i‖ ≤ A * M ^ i * (i.factorial : ℝ))
    (hb : ∀ j, j < J → ‖b j‖ ≤ B * M ^ j * (j.factorial : ℝ)) :
    ‖∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i ∈ Finset.range (k + 1),
        (if i < J then a i else 0) * (if k - i < J then b (k - i) else 0)) * q⁻¹ ^ k‖ ≤
      4 * (A * B) * (1 / 2) ^ J :=
  (truncTail_factorial_bound a b A B M J hA hB (le_trans zero_le_one hM) ha hb q⁻¹).trans
    (truncTail_geom_bound A B M p hA hB hM hp hpM J q hq hJ)

/-- Infinite-anchor coefficients of the product: the product of the two expansions in `z`,
truncated in `q⁻¹`. -/
private lemma pInfinite_formal (I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (hr : 0 < r)
    (α : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖pInfinite I₁ I₂ α q w - ∑ k ∈ Finset.range J,
            (iteratedDeriv α (fun z => pFormal I₁ I₂ k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
          constant * Real.exp (-(decay * ‖q‖)) := by
  choose P₁ hP₁pos hP₁ using I₁.infinite_formal
  choose P₂ hP₂pos hP₂ using I₂.infinite_formal
  choose D₁ hD₁ using I₁.innerInfinite_bound
  choose D₂ hD₂ using I₂.innerInfinite_bound
  set M : ℝ := max I₁.gevrey I₂.gevrey with hMdef
  have hgM₁ : I₁.gevrey ≤ M := le_max_left _ _
  have hgM₂ : I₂.gevrey ≤ M := le_max_right _ _
  have hM : 1 ≤ M := le_max_of_le_left I₁.one_le_gevrey
  have hM0 : 0 ≤ M := by linarith
  have hmin : 0 < min I₁.formalRadius I₂.formalRadius :=
    lt_min (by linarith [I₁.formalRadius_gt]) (by linarith [I₂.formalRadius_gt])
  set ρ : ℝ := min I₁.formalRadius I₂.formalRadius / 2 with hρdef
  have hρ0 : 0 < ρ := div_pos hmin two_pos
  have hρ1 : ρ < I₁.formalRadius := by
    have := min_le_left I₁.formalRadius I₂.formalRadius; linarith
  have hρ2 : ρ < I₂.formalRadius := by
    have := min_le_right I₁.formalRadius I₂.formalRadius; linarith
  obtain ⟨m₀, hm₀pos, hm₀⟩ := exists_common_le (Finset.range (α + 1))
    (fun i => min (P₁ i) (P₂ i)) (fun i _ => lt_min (hP₁pos i) (hP₂pos i))
  refine ⟨min m₀ (1 / (8 * M)), lt_min hm₀pos (div_pos one_pos (by linarith)), ?_⟩
  intro p hp hpp
  have hpm : p ≤ m₀ := hpp.trans (min_le_left _ _)
  have hpi : ∀ i ∈ Finset.range (α + 1), p ≤ P₁ i ∧ p ≤ P₂ i := fun i hi =>
    le_min_iff.1 (hpm.trans (hm₀ i hi))
  have hp8 : p ≤ 1 / (8 * M) := hpp.trans (min_le_right _ _)
  have hp8' : p * (8 * M) ≤ 1 := (le_div_iff₀ (by linarith)).1 hp8
  have hpM : 2 * p * M ≤ 1 / 4 := by nlinarith [hp8']
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdT0 : 0 < p * Real.log 2 / 2 := div_pos (mul_pos hp hlog) two_pos
  -- per-index choices for the two factors
  have H₁ : ∀ i ∈ Finset.range (α + 1), ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
        ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
          ‖I₁.innerInfinite i q w - ∑ k ∈ Finset.range J,
            (iteratedDeriv i (fun z => I₁.innerFormal k z w) 0 / (i.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            C * Real.exp (-(d * ‖q‖)) := fun i hi => by
    obtain ⟨d, C, hd, hC, h⟩ := hP₁ i p hp (hpi i hi).1
    exact ⟨d, C, hd, hC, h⟩
  have H₂ : ∀ i ∈ Finset.range (α + 1), ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
        ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
          ‖I₂.innerInfinite i q w - ∑ k ∈ Finset.range J,
            (iteratedDeriv i (fun z => I₂.innerFormal k z w) 0 / (i.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            C * Real.exp (-(d * ‖q‖)) := fun i hi => by
    obtain ⟨d, C, hd, hC, h⟩ := hP₂ i p hp (hpi i hi).2
    exact ⟨d, C, hd, hC, h⟩
  choose! d₁ C₁ hd₁ hC₁ hQ₁ using H₁
  choose! d₂ C₂ hd₂ hC₂ hQ₂ using H₂
  have hsub : ∀ i ∈ Finset.range (α + 1), α - i ∈ Finset.range (α + 1) := fun i hi =>
    Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega)
  obtain ⟨m, hmpos, hm⟩ := exists_common_le (Finset.range (α + 1))
    (fun i => min (d₁ i) (min (d₂ (α - i)) (p * Real.log 2 / 2)))
    (fun i hi => lt_min (hd₁ i hi) (lt_min (hd₂ (α - i) (hsub i hi)) hdT0))
  have hmd : ∀ i ∈ Finset.range (α + 1), m ≤ d₁ i ∧ m ≤ d₂ (α - i) ∧
      m ≤ p * Real.log 2 / 2 := fun i hi => by
    have := hm i hi
    exact ⟨(this.trans (min_le_left _ _)),
      ((this.trans (min_le_right _ _)).trans (min_le_left _ _)),
      ((this.trans (min_le_right _ _)).trans (min_le_right _ _))⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, ∀ i, κ i = C₁ i * max (D₂ (α - i)) 0 +
      (max (D₁ i) 0 + C₁ i) * C₂ (α - i) + 4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) +
      max (D₁ i) 0 * max (D₂ (α - i)) 0 := ⟨_, fun i => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i ∈ Finset.range (α + 1), κ i := ⟨_, rfl⟩
  have hκnn : ∀ i ∈ Finset.range (α + 1), 0 ≤ κ i := by
    intro i hi
    rw [hκ i]
    have h1 := hC₁ i hi
    have h2 := hC₂ (α - i) (hsub i hi)
    have h3 : 0 ≤ M / ρ ^ i := div_nonneg hM0 (pow_nonneg hρ0.le _)
    have h4 : 0 ≤ M / ρ ^ (α - i) := div_nonneg hM0 (pow_nonneg hρ0.le _)
    have h5 : 0 ≤ max (D₂ (α - i)) 0 := le_max_right _ _
    have h6 : 0 ≤ max (D₁ i) 0 := le_max_right _ _
    have h7 : 0 ≤ C₁ i * max (D₂ (α - i)) 0 := mul_nonneg h1.le h5
    have h8 : 0 ≤ (max (D₁ i) 0 + C₁ i) * C₂ (α - i) :=
      mul_nonneg (add_nonneg h6 h1.le) h2.le
    have h9 : 0 ≤ 4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) :=
      mul_nonneg (by norm_num) (mul_nonneg h3 h4)
    have h10 : 0 ≤ max (D₁ i) 0 * max (D₂ (α - i)) 0 := mul_nonneg h6 h5
    linarith
  have hKnn : 0 ≤ K := by
    rw [hK]; exact Finset.sum_nonneg hκnn
  refine ⟨m, K + 1, hmpos, by linarith, ?_⟩
  intro q w hq hw J hJ1 hJ2
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  set E : ℝ := Real.exp (-(m * ‖q‖)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the coefficient identity
  have hcoef : ∀ k ∈ Finset.range J,
      iteratedDeriv α (fun z => pFormal I₁ I₂ k z w) 0 / (α.factorial : ℂ) =
        ∑ i ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (k + 1),
          cF I₁ w j i * cF I₂ w (k - j) (α - i) := fun k _ =>
    pFormal_coeff_eq I₁ I₂ hr w hw α k
  have hL : ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => pFormal I₁ I₂ k z w) 0 /
        (α.factorial : ℂ)) * q⁻¹ ^ k =
      ∑ i ∈ Finset.range (α + 1), ∑ k ∈ Finset.range J,
        (∑ j ∈ Finset.range (k + 1), cF I₁ w j i * cF I₂ w (k - j) (α - i)) * q⁻¹ ^ k := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoef k hk]]
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have hsplit : pInfinite I₁ I₂ α q w - ∑ k ∈ Finset.range J,
      (iteratedDeriv α (fun z => pFormal I₁ I₂ k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k =
      ∑ i ∈ Finset.range (α + 1), (I₁.innerInfinite i q w * I₂.innerInfinite (α - i) q w -
        ∑ k ∈ Finset.range J,
          (∑ j ∈ Finset.range (k + 1), cF I₁ w j i * cF I₂ w (k - j) (α - i)) * q⁻¹ ^ k) := by
    rw [hL, Finset.sum_sub_distrib]
    rfl
  rw [hsplit]
  rcases hq0.eq_or_lt with hq00 | hqpos
  · -- `q = 0`: no truncation terms, and the exponential factor is one
    have hq0' : ‖q‖ = 0 := hq00.symm
    have hJ0 : J = 0 := by
      have hle : (J : ℝ) ≤ 0 := by
        have := hJ2; rw [hq0', mul_zero] at this; exact this
      exact Nat.cast_eq_zero.1 (le_antisymm hle (Nat.cast_nonneg J))
    subst hJ0
    have hE1 : E = 1 := by rw [hE, hq0', mul_zero, neg_zero, Real.exp_zero]
    rw [hE1, mul_one]
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    refine (norm_sum_le _ _).trans ?_
    have hsumle : ∑ i ∈ Finset.range (α + 1),
        ‖I₁.innerInfinite i q w * I₂.innerInfinite (α - i) q w‖ ≤
        ∑ i ∈ Finset.range (α + 1), κ i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul]
      have hxy : ‖I₁.innerInfinite i q w‖ * ‖I₂.innerInfinite (α - i) q w‖ ≤
          max (D₁ i) 0 * max (D₂ (α - i)) 0 :=
        mul_le_mul ((hD₁ i q w hq hw).trans (le_max_left _ _))
          ((hD₂ (α - i) q w hq hw).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      have hge : max (D₁ i) 0 * max (D₂ (α - i)) 0 ≤ κ i := by
        rw [hκ i]
        have h1 := hC₁ i hi
        have h2 := hC₂ (α - i) (hsub i hi)
        have h3 : 0 ≤ M / ρ ^ i := div_nonneg hM0 (pow_nonneg hρ0.le _)
        have h4 : 0 ≤ M / ρ ^ (α - i) := div_nonneg hM0 (pow_nonneg hρ0.le _)
        have h5 : 0 ≤ max (D₂ (α - i)) 0 := le_max_right _ _
        have h6 : 0 ≤ max (D₁ i) 0 := le_max_right _ _
        have h7 : 0 ≤ C₁ i * max (D₂ (α - i)) 0 := mul_nonneg h1.le h5
        have h8 : 0 ≤ (max (D₁ i) 0 + C₁ i) * C₂ (α - i) :=
          mul_nonneg (add_nonneg h6 h1.le) h2.le
        have h9 : 0 ≤ 4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) :=
          mul_nonneg (by norm_num) (mul_nonneg h3 h4)
        linarith
      exact hxy.trans hge
    linarith [hsumle, hK]
  · -- `q ≠ 0`: the main estimate, index by index
    have hqne : 0 < ‖q‖ := hqpos
    have hterm : ∀ i ∈ Finset.range (α + 1),
        ‖I₁.innerInfinite i q w * I₂.innerInfinite (α - i) q w -
          ∑ k ∈ Finset.range J,
            (∑ j ∈ Finset.range (k + 1), cF I₁ w j i * cF I₂ w (k - j) (α - i)) * q⁻¹ ^ k‖ ≤
        E * κ i := by
      intro i hi
      have hTC := truncCauchy_eq (fun j => cF I₁ w j i) (fun j => cF I₂ w j (α - i)) q⁻¹ J
      beta_reduce at hTC
      have hTail := tail_small (fun j => cF I₁ w j i) (fun j => cF I₂ w j (α - i))
        (M / ρ ^ i) (M / ρ ^ (α - i)) M p (div_nonneg hM0 (pow_nonneg hρ0.le _))
        (div_nonneg hM0 (pow_nonneg hρ0.le _)) hM hp hpM J q hqne hJ2
        (fun j _ => factor_coeff_bound I₁ M ρ hgM₁ hρ0 hρ1 j i w hw)
        (fun j _ => factor_coeff_bound I₂ M ρ hgM₂ hρ0 hρ2 j (α - i) w hw)
      beta_reduce at hTail
      have hhalf := half_pow_le_exp p hp q J hJ1
      have hTailE : ‖∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i' ∈ Finset.range (k + 1),
          (if i' < J then cF I₁ w i' i else 0) *
            (if k - i' < J then cF I₂ w (k - i') (α - i) else 0)) * q⁻¹ ^ k‖ ≤
          4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) * E := by
        refine hTail.trans ?_
        have hdE : Real.exp (-((p * Real.log 2 / 2) * ‖q‖)) ≤ E :=
          exp_neg_mono (hmd i hi).2.2 hq0
        have hAB : 0 ≤ 4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) :=
          mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hM0 (pow_nonneg hρ0.le _))
            (div_nonneg hM0 (pow_nonneg hρ0.le _)))
        exact mul_le_mul_of_nonneg_left (hhalf.trans hdE) hAB
      have hx : ‖I₁.innerInfinite i q w - ∑ k ∈ Finset.range J,
            cF I₁ w k i * q⁻¹ ^ k‖ ≤ C₁ i * E :=
        (hQ₁ i hi q w hq hw J hJ1 hJ2).trans
          (mul_le_mul_of_nonneg_left (exp_neg_mono (hmd i hi).1 hq0) (hC₁ i hi).le)
      have hy : ‖I₂.innerInfinite (α - i) q w‖ ≤ max (D₂ (α - i)) 0 :=
        (hD₂ (α - i) q w hq hw).trans (le_max_left _ _)
      have hx1 : ‖I₁.innerInfinite i q w - ∑ k ∈ Finset.range J,
            cF I₁ w k i * q⁻¹ ^ k‖ ≤ C₁ i :=
        (hQ₁ i hi q w hq hw J hJ1 hJ2).trans
          (mul_le_of_le_one_right (hC₁ i hi).le
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hd₁ i hi).le hq0))))
      have hs : ‖∑ k ∈ Finset.range J, cF I₁ w k i * q⁻¹ ^ k‖ ≤ max (D₁ i) 0 + C₁ i := by
        have hx0 : ‖I₁.innerInfinite i q w‖ ≤ max (D₁ i) 0 :=
          (hD₁ i q w hq hw).trans (le_max_left _ _)
        calc ‖∑ k ∈ Finset.range J, cF I₁ w k i * q⁻¹ ^ k‖
            = ‖I₁.innerInfinite i q w - (I₁.innerInfinite i q w -
                ∑ k ∈ Finset.range J, cF I₁ w k i * q⁻¹ ^ k)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖I₁.innerInfinite i q w‖ + ‖I₁.innerInfinite i q w -
                ∑ k ∈ Finset.range J, cF I₁ w k i * q⁻¹ ^ k‖ := norm_sub_le _ _
          _ ≤ max (D₁ i) 0 + C₁ i := add_le_add hx0 hx1
      have hyt : ‖I₂.innerInfinite (α - i) q w - ∑ k ∈ Finset.range J,
            cF I₂ w k (α - i) * q⁻¹ ^ k‖ ≤ C₂ (α - i) * E :=
        (hQ₂ (α - i) (hsub i hi) q w hq hw J hJ1 hJ2).trans
          (mul_le_mul_of_nonneg_left (exp_neg_mono (hmd i hi).2.1 hq0) (hC₂ (α - i) (hsub i hi)).le)
      have hsplit2 := split_bound (I₁.innerInfinite i q w) (I₂.innerInfinite (α - i) q w)
        (∑ k ∈ Finset.range J, cF I₁ w k i * q⁻¹ ^ k)
        (∑ k ∈ Finset.range J, cF I₂ w k (α - i) * q⁻¹ ^ k)
        (∑ k ∈ Finset.range J,
          (∑ j ∈ Finset.range (k + 1), cF I₁ w j i * cF I₂ w (k - j) (α - i)) * q⁻¹ ^ k)
        (∑ k ∈ Finset.Ico J (2 * J + 1), (∑ i' ∈ Finset.range (k + 1),
          (if i' < J then cF I₁ w i' i else 0) *
            (if k - i' < J then cF I₂ w (k - i') (α - i) else 0)) * q⁻¹ ^ k)
        hTC (C₁ i * E) (max (D₂ (α - i)) 0) (max (D₁ i) 0 + C₁ i) (C₂ (α - i) * E)
        (4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) * E) hx hy hs hyt hTailE
        (mul_nonneg (hC₁ i hi).le hE0.le) (le_max_right _ _)
        (add_nonneg (le_max_right _ _) (hC₁ i hi).le)
        (mul_nonneg (hC₂ (α - i) (hsub i hi)).le hE0.le)
      have hκE : C₁ i * E * max (D₂ (α - i)) 0 + (max (D₁ i) 0 + C₁ i) * (C₂ (α - i) * E) +
          4 * ((M / ρ ^ i) * (M / ρ ^ (α - i))) * E ≤ E * κ i := by
        rw [hκ i]
        have hDD : 0 ≤ max (D₁ i) 0 * max (D₂ (α - i)) 0 :=
          mul_nonneg (le_max_right _ _) (le_max_right _ _)
        nlinarith [mul_nonneg hE0.le hDD]
      exact hsplit2.trans hκE
    calc ‖∑ i ∈ Finset.range (α + 1), (I₁.innerInfinite i q w * I₂.innerInfinite (α - i) q w -
          ∑ k ∈ Finset.range J,
            (∑ j ∈ Finset.range (k + 1), cF I₁ w j i * cF I₂ w (k - j) (α - i)) * q⁻¹ ^ k)‖
        ≤ ∑ i ∈ Finset.range (α + 1), ‖I₁.innerInfinite i q w * I₂.innerInfinite (α - i) q w -
          ∑ k ∈ Finset.range J,
            (∑ j ∈ Finset.range (k + 1), cF I₁ w j i * cF I₂ w (k - j) (α - i)) * q⁻¹ ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (α + 1), E * κ i := Finset.sum_le_sum hterm
      _ = E * K := by rw [hK, Finset.mul_sum]
      _ ≤ (K + 1) * E := by nlinarith [hE0]

end ProductFields

/-- Link of the product: when both factors are linked to actual quantities, their product is
linked to the product inner factor, up to an exponentially small error. -/
private lemma mul_link {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (s₀ : ℝ) (I I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper) (hr : 0 < r)
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ R : ℝ,
      R ≤ 4 * 2 * ‖Q‖ → chargeArguments d q Q ∈ Metric.ball 0 (2 * r) ∧
        ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖)
    (hI : ∀ R q z w, I.inner R q z w = I₁.inner R q z w * I₂.inner R q z w)
    {f₁ f₂ : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (h₁ : SlowChargeInnerLink s₀ I₁ f₁) (h₂ : SlowChargeInnerLink s₀ I₂ f₂) :
    SlowChargeInnerLink s₀ I (fun R q Q w => f₁ R q Q w * f₂ R q Q w) := by
  obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hl₁⟩ := h₁
  obtain ⟨T₂, d₂, C₂, hd₂, hC₂, hl₂⟩ := h₂
  set M : ℝ := max I₁.gevrey I₂.gevrey with hMdef
  have hM : 1 ≤ M := le_max_of_le_left I₁.one_le_gevrey
  have hM0 : 0 ≤ M := by linarith
  refine ⟨max T₁ T₂, min d₁ d₂, C₁ * (M + C₂) + M * C₂, lt_min hd₁ hd₂, ?_, ?_⟩
  · have h1 : 0 < C₁ * (M + C₂) := mul_pos hC₁ (by linarith)
    have h2 := mul_nonneg hM0 hC₂.le
    linarith
  intro q Q hwide hT w hw R hR1 hR2 hqR
  have hT₁ : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hT₂ : T₂ < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  have hqin : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hwide.1, hwide.2.2.2.1⟩
  obtain ⟨hball, hzR⟩ := hargs q Q hwide R hR2
  have hz : ‖chargeArguments d q Q 0‖ < 2 * r :=
    (norm_le_pi_norm (chargeArguments d q Q) 0).trans_lt (mem_ball_zero_iff.1 hball)
  have hA := hl₁ q Q hwide hT₁ w hw R hR1 hR2 hqR
  have hB := hl₂ q Q hwide hT₂ w hw R hR1 hR2 hqR
  have hIb₁ : ‖I₁.inner R q (chargeArguments d q Q 0) w‖ ≤ M :=
    (I₁.inner_bound R q _ w hqin hqR hz hw hzR).trans (le_max_left _ _)
  have hIb₂ : ‖I₂.inner R q (chargeArguments d q Q 0) w‖ ≤ M :=
    (I₂.inner_bound R q _ w hqin hqR hz hw hzR).trans (le_max_right _ _)
  have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  set E : ℝ := Real.exp (-(min d₁ d₂ * ‖Q‖)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hA' : ‖f₁ R q Q w - I₁.inner R q (chargeArguments d q Q 0) w‖ ≤ C₁ * E :=
    hA.trans (mul_le_mul_of_nonneg_left (exp_neg_mono (min_le_left _ _) hQ0) hC₁.le)
  have hB' : ‖f₂ R q Q w - I₂.inner R q (chargeArguments d q Q 0) w‖ ≤ C₂ * E :=
    hB.trans (mul_le_mul_of_nonneg_left (exp_neg_mono (min_le_right _ _) hQ0) hC₂.le)
  have hB1 : ‖f₂ R q Q w - I₂.inner R q (chargeArguments d q Q 0) w‖ ≤ C₂ :=
    hB.trans (mul_le_of_le_one_right hC₂.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hd₂.le) hQ0))))
  have hf2 : ‖f₂ R q Q w‖ ≤ M + C₂ := by
    have e : f₂ R q Q w = I₂.inner R q (chargeArguments d q Q 0) w +
        (f₂ R q Q w - I₂.inner R q (chargeArguments d q Q 0) w) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hIb₂ hB1)
  rw [hI]
  have key : f₁ R q Q w * f₂ R q Q w - I₁.inner R q (chargeArguments d q Q 0) w *
      I₂.inner R q (chargeArguments d q Q 0) w =
      (f₁ R q Q w - I₁.inner R q (chargeArguments d q Q 0) w) * f₂ R q Q w +
        I₁.inner R q (chargeArguments d q Q 0) w *
          (f₂ R q Q w - I₂.inner R q (chargeArguments d q Q 0) w) := by ring
  show ‖f₁ R q Q w * f₂ R q Q w - I₁.inner R q (chargeArguments d q Q 0) w *
      I₂.inner R q (chargeArguments d q Q 0) w‖ ≤ _
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hS : ‖f₁ R q Q w - I₁.inner R q (chargeArguments d q Q 0) w‖ * ‖f₂ R q Q w‖ ≤
      (C₁ * E) * (M + C₂) :=
    mul_le_mul hA' hf2 (norm_nonneg _) (mul_nonneg hC₁.le hE0.le)
  have hS2 : ‖I₁.inner R q (chargeArguments d q Q 0) w‖ *
      ‖f₂ R q Q w - I₂.inner R q (chargeArguments d q Q 0) w‖ ≤ M * (C₂ * E) :=
    mul_le_mul hIb₁ hB' (norm_nonneg _) hM0
  have hfin : (C₁ * E) * (M + C₂) + M * (C₂ * E) = (C₁ * (M + C₂) + M * C₂) * E := by ring
  linarith [hS, hS2, hfin]

/-- The product of two actual inner quantities with inner factors has the product inner factor.
Proof sketch: `inner := I₁.inner · I₂.inner`, `innerFormal k := ∑_{k' ≤ k} I₁.innerFormal k' · I₂.innerFormal (k - k')`,
`innerInfinite α := ∑_{α' ≤ α} I₁.innerInfinite α' · I₂.innerInfinite (α - α')`, `formalRadius := min`,
`gevrey := 3 * (max g₁ g₂) ^ 2`. `inner_anchor`: `a₁ a₂ - b₁ b₂ = a₁ (a₂ - b₂) + b₂ (a₁ - b₁)` with the bounds at `R`
(cap at `R ≤ R'`) and at `R'` (`‖q‖ < 2 R ≤ 2 R'`). `inner_formal`, `infinite_formal`: products of two truncations
plus the cross terms `k + k' ≥ J` as in `exists_fringeCoeff_innerFormal`; the `z`-Taylor coefficient of the product
of the `innerFormal`'s is the Cauchy product of their coefficients (Leibniz rule for `iteratedDeriv`), each bounded by
`g^{k+1} k! / ρ^α` (Cauchy estimate on `‖z‖ < ρ < formalRadius`). `inner_infinite`: `In₁ In₂ - [T₁ T₂]_{<N} =
(In₁ - T₁) In₂ + T₁ (In₂ - T₂) + [T₁ T₂]_{≥N}` with `‖T_i‖ ≤ C_N`, `‖z‖ < r`. Link: `f₁ f₂ - I₁ I₂ = (f₁ - I₁) f₂ + I₁ (f₂ - I₂)`,
`‖f₂‖ ≤ g₂ + C₂` at the actual arguments (`hargs`, `inner_bound`).
Source: `06-additive.tex:1005–1020,1162–1196`. -/
theorem SlowChargeInner.exists_mul_link {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ R : ℝ,
      R ≤ 4 * 2 * ‖Q‖ → chargeArguments d q Q ∈ Metric.ball 0 (2 * r) ∧
        ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖)
    {I₁ I₂ : SlowChargeInner d r θ₀ α₀ room upper} {f₁ f₂ : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (h₁ : SlowChargeInnerLink s₀ I₁ f₁) (h₂ : SlowChargeInnerLink s₀ I₂ f₂) :
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      SlowChargeInnerLink s₀ I (fun R q Q w => f₁ R q Q w * f₂ R q Q w) := by
  refine ⟨{ inner := pInner I₁ I₂
            innerFormal := pFormal I₁ I₂
            innerInfinite := pInfinite I₁ I₂
            formalRadius := min I₁.formalRadius I₂.formalRadius
            formalRadius_gt := lt_min I₁.formalRadius_gt I₂.formalRadius_gt
            gevrey := 3 * (max I₁.gevrey I₂.gevrey) ^ 2
            one_le_gevrey := by
              have h : I₁.gevrey ≤ max I₁.gevrey I₂.gevrey := le_max_left _ _
              have h1 : 1 ≤ max I₁.gevrey I₂.gevrey := le_max_of_le_left I₁.one_le_gevrey
              nlinarith
            inner_analytic := fun R => pInner_analytic I₁ I₂ R
            inner_bound := fun R q z w hq hqR hz hw hzR => pInner_bound I₁ I₂ R q z w hq hqR hz hw hzR
            inner_anchor := pInner_anchor I₁ I₂
            innerFormal_analytic := fun k => pFormal_analytic I₁ I₂ k
            innerFormal_bound := fun k z w hz hw => pFormal_bound I₁ I₂ k z w hz hw
            inner_formal := pInner_formal I₁ I₂
            innerInfinite_analytic := fun α => pInfinite_analytic I₁ I₂ α
            innerInfinite_bound := fun α => pInfinite_bound I₁ I₂ α
            inner_infinite := fun N => pInner_infinite I₁ I₂ hr N
            infinite_formal := fun α => pInfinite_formal I₁ I₂ hr α }, ?_⟩
  exact mul_link s₀ _ I₁ I₂ hr hargs (fun R q z w => rfl) h₁ h₂

end Hilbert16.AdditiveA
