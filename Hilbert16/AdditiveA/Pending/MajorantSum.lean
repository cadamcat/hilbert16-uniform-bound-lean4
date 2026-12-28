import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.Pending.PolyCoeffFacts
import Hilbert16.AdditiveA.Pending.PolyMajorant
/-! # A non-singular majorant recursion -/

noncomputable section

namespace Hilbert16.AdditiveA

open Polynomial

private theorem coeff_pow_eq_of_coeff_eq {R : Type*} [Semiring R] (P Q : R[X]) (k : ℕ)
    (h : ∀ i ≤ k, P.coeff i = Q.coeff i) :
    ∀ j, ∀ d ≤ k, (P ^ j).coeff d = (Q ^ j).coeff d := by
  intro j
  induction j with
  | zero =>
      intro d hd
      simp only [pow_zero]
  | succ j ih =>
      intro d hd
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      have hx1 : x.1 ≤ k := by omega
      have hx2 : x.2 ≤ k := by omega
      rw [ih x.1 hx1, h x.2 hx2]

private theorem coeff_pow_zero_of_lt {R : Type*} [Semiring R] (P : R[X]) (hP0 : P.coeff 0 = 0) :
    ∀ j, ∀ k < j, (P ^ j).coeff k = 0 := by
  intro j
  induction j with
  | zero =>
      intro k hk
      omega
  | succ j ih =>
      intro k hk
      rw [pow_succ, coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, hP0, mul_zero]
      · have hx1 : x.1 < j := by omega
        rw [ih x.1 hx1, zero_mul]

private lemma sum_half_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h_eq : ∀ m, ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j = 2 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2) := by ring
        linarith
  rw [h_eq]
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma geom_sum_le_two {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), u ^ j ≤ 2 := by
  have h_le : ∀ j, u ^ j ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hu hu0 (by positivity)
  calc
    ∑ j ∈ Finset.range (n + 1), u ^ j ≤ ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => h_le j
    _ ≤ 2 := sum_half_pow_le n

private def polyTrunc (m : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C (m i) * Polynomial.X ^ i

private lemma polyTrunc_coeff (m : ℕ → ℝ) (n : ℕ) (d : ℕ) :
    (polyTrunc m n).coeff d = if d ≤ n then m d else 0 := by
  dsimp [polyTrunc]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b hb hbd
      split_ifs with hdb
      · exfalso; exact hbd hdb.symm
      · rfl
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    split_ifs; omega; rfl

private lemma polyTrunc_coeff_nonneg_of_le (m : ℕ → ℝ) (k : ℕ) (hm : ∀ i ≤ k, 0 ≤ m i) :
    ∀ d, 0 ≤ (polyTrunc m k).coeff d := by
  intro d
  rw [polyTrunc_coeff]
  split_ifs with hd
  · exact hm d hd
  · exact le_rfl

private lemma polyTrunc_eval_one (m : ℕ → ℝ) (n : ℕ) :
    (polyTrunc m n).eval 1 = ∑ i ∈ Finset.range (n + 1), m i := by
  dsimp [polyTrunc]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

private lemma polyTrunc_coeff_agree (m : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) (i : ℕ) (hi : i ≤ k) :
    (polyTrunc m k).coeff i = (polyTrunc m n).coeff i := by
  rw [polyTrunc_coeff, polyTrunc_coeff]
  have : i ≤ n := by omega
  simp [hi, this]

private lemma polyTrunc_coeff_zero (m : ℕ → ℝ) (n : ℕ) (hm0 : m 0 = 0) :
    (polyTrunc m n).coeff 0 = 0 := by
  rw [polyTrunc_coeff]
  simp [hm0]

private lemma polyTrunc_pow_coeff_nonneg (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i) (n : ℕ) :
    ∀ j d, 0 ≤ ((polyTrunc m n) ^ j).coeff d := by
  intro j d
  have hnn : ∀ d, 0 ≤ (polyTrunc m n).coeff d :=
    polyTrunc_coeff_nonneg_of_le m n (fun i _ => hm i)
  exact poly_majorant_facts.2.1 (polyTrunc m n) hnn j d

private lemma polyTrunc_pow_sum_coeff_le (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i) (n : ℕ) (j : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k ≤ (∑ i ∈ Finset.range (n + 1), m i) ^ j := by
  have hfacts := poly_majorant_facts.2.2 ((polyTrunc m n) ^ j)
    (fun d => polyTrunc_pow_coeff_nonneg m hm n j d) (1 : ℝ) (by norm_num) (n + 1)
  simp only [one_pow, mul_one] at hfacts
  rw [Polynomial.eval_pow, polyTrunc_eval_one] at hfacts
  exact hfacts

private lemma gevreyMajorant_nonneg {ε B s : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    ∀ k, 0 ≤ gevreyMajorant ε B s k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
        rw [gevreyMajorant.eq_1]
    | succ k =>
        rw [gevreyMajorant.eq_2]
        refine mul_nonneg hε ?_
        apply add_nonneg (ih k (by omega))
        refine Finset.sum_nonneg fun j hj => ?_
        have hsj : 0 ≤ s ^ j := pow_nonneg hs.le j
        have hBs : 0 ≤ B / s ^ j := div_nonneg hB hsj
        refine mul_nonneg hBs ?_
        rw [Fin.sum_univ_eq_sum_range (fun i => C (gevreyMajorant ε B s i) * X ^ i)]
        change 0 ≤ ((polyTrunc (gevreyMajorant ε B s) k) ^ j).coeff k
        exact poly_majorant_facts.2.1 _ (polyTrunc_coeff_nonneg_of_le _ k (fun i hi => ih i (by omega))) j k

private lemma gevreyMajorant_step_eq (ε B s : ℝ) (n : ℕ) (k : ℕ) (hkn : k ≤ n) :
    gevreyMajorant ε B s (k + 1) =
      ε * (gevreyMajorant ε B s k +
        ∑ j ∈ Finset.range (n + 1), B / s ^ j *
          ((polyTrunc (gevreyMajorant ε B s) n) ^ j).coeff k) := by
  set m := gevreyMajorant ε B s
  have hm0 : m 0 = 0 := gevreyMajorant.eq_1 ε B s
  have hq0 : (polyTrunc m n).coeff 0 = 0 := polyTrunc_coeff_zero m n hm0
  have h_unfold : m (k + 1) = ε * (m k + ∑ j ∈ Finset.range (k + 1), B / s ^ j * ((polyTrunc m k) ^ j).coeff k) := by
    change gevreyMajorant ε B s (k + 1) = _
    rw [gevreyMajorant.eq_2, Fin.sum_univ_eq_sum_range (fun i => C (m i) * X ^ i)]
    rfl
  rw [h_unfold]
  congr 1
  congr 1
  have h_inner : ∀ j ∈ Finset.range (k + 1),
      ((polyTrunc m k) ^ j).coeff k = ((polyTrunc m n) ^ j).coeff k := by
    intro j hj
    exact coeff_pow_eq_of_coeff_eq (polyTrunc m k) (polyTrunc m n) k
      (fun i hi => polyTrunc_coeff_agree m hkn i hi) j k le_rfl
  have h_sum1 : ∑ j ∈ Finset.range (k + 1), B / s ^ j * ((polyTrunc m k) ^ j).coeff k =
      ∑ j ∈ Finset.range (k + 1), B / s ^ j * ((polyTrunc m n) ^ j).coeff k :=
    Finset.sum_congr rfl (fun j hj => by rw [h_inner j hj])
  rw [h_sum1]
  apply Finset.sum_subset (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega)
  intro j hj hnot
  rw [Finset.mem_range] at hj hnot
  have hkj : k < j := by omega
  have hzero := coeff_pow_zero_of_lt (polyTrunc m n) hq0 j k hkj
  rw [hzero, mul_zero]

/- Proof sketch. Let `m = gevreyMajorant ε B s`; nonnegativity by strong induction
(`poly_majorant_facts`, nonnegative coefficients of powers). The recursion is the defining
equation (`gevreyMajorant`, `Fin.sum_univ_eq_sum_range`). Put `q_n = ∑_{i ≤ n} C (m i) X ^ i` (zero constant term as `m 0 = 0`,
nonnegative coefficients) and `S_n = q_n.eval 1 = ∑_{k ≤ n} m k`. Induction on `n`:
`S_0 = 0`. For `k ≤ n`, `(q_k ^ j).coeff k = (q_n ^ j).coeff k` (adding higher monomials does
not change coefficients up to degree `k`; `poly_coeff_facts` or a direct `coeff_pow` argument),
and `(q ^ j).coeff k = 0` for `j > k`. Hence
`S_{n+1} = ∑_{k ≤ n} m (k+1) ≤ ε (S_n + ∑_{j ≤ n} B / s ^ j ∑_{k ≤ n} (q_n ^ j).coeff k)
≤ ε (S_n + ∑_j B / s ^ j S_n ^ j)` (`poly_majorant_facts`, evaluation at `1`), and with
`S_n ≤ s / 2` the geometric sum is at most `2 B`, so `S_{n+1} ≤ ε (s / 2 + 2 B) ≤ s / 2`. -/
/-- The majorant sequence is nonnegative and, for a small factor `ε`, all its
partial sums are at most `s / 2`. -/
theorem majorant_sum_bound {ε B s : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hεs : ε * (s / 2 + 2 * B) ≤ s / 2) :
    (∀ k, 0 ≤ gevreyMajorant ε B s k) ∧
      ∀ n, ∑ k ∈ Finset.range (n + 1), gevreyMajorant ε B s k ≤ s / 2 := by
  set m := gevreyMajorant ε B s with hmdef
  have hmnn : ∀ k, 0 ≤ m k := gevreyMajorant_nonneg hs hB hε
  have hm0 : m 0 = 0 := gevreyMajorant.eq_1 ε B s
  refine ⟨hmnn, ?_⟩
  intro n
  induction n with
  | zero =>
      rw [Finset.sum_range_one, hm0]
      linarith
  | succ n ih =>
      rw [Finset.sum_range_succ', hm0, add_zero]
      have h_step : ∀ k ∈ Finset.range (n + 1),
          m (k + 1) = ε * (m k + ∑ j ∈ Finset.range (n + 1), B / s ^ j *
            ((polyTrunc m n) ^ j).coeff k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        exact gevreyMajorant_step_eq ε B s n k (by omega)
      have h_sum_step : ∑ k ∈ Finset.range (n + 1), m (k + 1) =
          ∑ k ∈ Finset.range (n + 1), ε * (m k + ∑ j ∈ Finset.range (n + 1), B / s ^ j *
            ((polyTrunc m n) ^ j).coeff k) :=
        Finset.sum_congr rfl h_step
      rw [h_sum_step, ← Finset.mul_sum]
      have h_split : ∑ k ∈ Finset.range (n + 1), (m k + ∑ j ∈ Finset.range (n + 1), B / s ^ j *
            ((polyTrunc m n) ^ j).coeff k) =
          (∑ k ∈ Finset.range (n + 1), m k) +
            ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), B / s ^ j *
              ((polyTrunc m n) ^ j).coeff k :=
        Finset.sum_add_distrib
      rw [h_split]
      have h_comm : ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), B / s ^ j *
            ((polyTrunc m n) ^ j).coeff k =
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), B / s ^ j *
            ((polyTrunc m n) ^ j).coeff k :=
        Finset.sum_comm
      rw [h_comm]
      have h_factor : ∀ j ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1), B / s ^ j * ((polyTrunc m n) ^ j).coeff k =
            (B / s ^ j) * ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k := by
        intro j hj
        rw [Finset.mul_sum]
      have h_factor_sum : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), B / s ^ j *
            ((polyTrunc m n) ^ j).coeff k =
          ∑ j ∈ Finset.range (n + 1), (B / s ^ j) *
            ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k :=
        Finset.sum_congr rfl h_factor
      rw [h_factor_sum]
      set Sn := ∑ k ∈ Finset.range (n + 1), m k with hSndef
      have hSn_nonneg : 0 ≤ Sn := Finset.sum_nonneg fun k _ => hmnn k
      have h_coeff_le : ∀ j ∈ Finset.range (n + 1),
          (B / s ^ j) * ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k ≤
            (B / s ^ j) * Sn ^ j := by
        intro j hj
        have hBs_nonneg : 0 ≤ B / s ^ j := div_nonneg hB (pow_nonneg hs.le j)
        have h_sum_le := polyTrunc_pow_sum_coeff_le m hmnn n j
        exact mul_le_mul_of_nonneg_left h_sum_le hBs_nonneg
      have h_sum_coeff_le : ∑ j ∈ Finset.range (n + 1), (B / s ^ j) *
            ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k ≤
          ∑ j ∈ Finset.range (n + 1), (B / s ^ j) * Sn ^ j :=
        Finset.sum_le_sum h_coeff_le
      have h_pow_div : ∀ j, (B / s ^ j) * Sn ^ j = B * (Sn / s) ^ j := by
        intro j
        rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
      have h_pow_sum_eq : ∑ j ∈ Finset.range (n + 1), (B / s ^ j) * Sn ^ j =
          B * ∑ j ∈ Finset.range (n + 1), (Sn / s) ^ j := by
        simp_rw [h_pow_div, ← Finset.mul_sum]
      rw [h_pow_sum_eq] at h_sum_coeff_le
      have hu0 : 0 ≤ Sn / s := div_nonneg hSn_nonneg hs.le
      have hu_le : Sn / s ≤ 1 / 2 := by
        rw [div_le_iff₀ hs]
        linarith [ih]
      have h_geom := geom_sum_le_two hu0 hu_le n
      have h_B_geom : B * ∑ j ∈ Finset.range (n + 1), (Sn / s) ^ j ≤ 2 * B := by
        nlinarith
      have h_double_le : ∑ j ∈ Finset.range (n + 1), (B / s ^ j) *
          ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k ≤ 2 * B :=
        h_sum_coeff_le.trans h_B_geom
      have h_total_le : Sn + ∑ j ∈ Finset.range (n + 1), (B / s ^ j) *
          ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k ≤ s / 2 + 2 * B := by
        linarith [ih, h_double_le]
      have h_final : ε * (Sn + ∑ j ∈ Finset.range (n + 1), (B / s ^ j) *
          ∑ k ∈ Finset.range (n + 1), ((polyTrunc m n) ^ j).coeff k) ≤
            ε * (s / 2 + 2 * B) :=
        mul_le_mul_of_nonneg_left h_total_le hε
      exact h_final.trans hεs

end Hilbert16.AdditiveA
