import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
/-!
# Products of reciprocal distances to one index
-/

noncomputable section

namespace Hilbert16.MixedLayers

open scoped BigOperators

lemma prod_range_succ_cast_eq_factorial (n : ℕ) :
    ∏ x ∈ Finset.range n, ((x + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

lemma succAbove_val (r : ℕ) (k : Fin (r + 1)) (i : Fin r) :
    (k.succAbove i : ℕ) = if (i : ℕ) < (k : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  split_ifs with h
  · have hlt : Fin.castSucc i < k := Fin.lt_def.mpr h
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · have hle : k ≤ Fin.castSucc i := Fin.le_def.mpr (not_lt.mp h)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    rfl

lemma prod_dist_eq_factorial_mul_factorial (r : ℕ) (k : Fin (r + 1)) :
    ∏ i : Fin r, |((k.succAbove i : ℕ) : ℝ) - ((k : ℕ) : ℝ)| =
      (k.val.factorial : ℝ) * ((r - k.val).factorial : ℝ) := by
  let k0 := (k : ℕ)
  let F : ℕ → ℝ := fun x ↦ |(((if x < k0 then x else x + 1) : ℕ) : ℝ) - (k0 : ℝ)|
  have h1 : (∏ i : Fin r, |((k.succAbove i : ℕ) : ℝ) - ((k : ℕ) : ℝ)|) = ∏ i : Fin r, F (i : ℕ) := by
    apply Finset.prod_congr rfl
    intro i _
    dsimp [F, k0]
    rw [succAbove_val]
  rw [h1, Fin.prod_univ_eq_prod_range F r]
  have hk0_le : k0 ≤ r := Nat.le_of_lt_succ k.isLt
  have hr_split : r = k0 + (r - k0) := (Nat.add_sub_of_le hk0_le).symm
  nth_rw 1 [hr_split]
  rw [Finset.prod_range_add]
  have h_left : ∏ x ∈ Finset.range k0, F x = (k0.factorial : ℝ) := by
    rw [← Finset.prod_range_reflect]
    have h_term : ∀ j ∈ Finset.range k0, F (k0 - 1 - j) = ((j + 1 : ℕ) : ℝ) := by
      intro j hj
      have hj_lt : j < k0 := Finset.mem_range.mp hj
      dsimp [F]
      have h_ite : (if k0 - 1 - j < k0 then k0 - 1 - j else k0 - 1 - j + 1) = k0 - 1 - j := by
        split_ifs with h
        · rfl
        · omega
      rw [h_ite]
      have h_sub_nat : k0 - 1 - j = k0 - (j + 1) := by omega
      have h_le : j + 1 ≤ k0 := by omega
      have h_eq : ((k0 - 1 - j : ℕ) : ℝ) - (k0 : ℝ) = - ((j + 1 : ℕ) : ℝ) := by
        rw [h_sub_nat, Nat.cast_sub h_le]
        ring
      rw [h_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg (j + 1))]
    rw [Finset.prod_congr rfl h_term]
    exact prod_range_succ_cast_eq_factorial k0
  have h_right : ∏ x ∈ Finset.range (r - k0), F (k0 + x) = ((r - k0).factorial : ℝ) := by
    have h_term : ∀ x ∈ Finset.range (r - k0), F (k0 + x) = ((x + 1 : ℕ) : ℝ) := by
      intro x _
      dsimp [F]
      have h_ite : (if k0 + x < k0 then k0 + x else k0 + x + 1) = k0 + x + 1 := by
        split_ifs with h
        · omega
        · rfl
      rw [h_ite]
      have h_eq : ((k0 + x + 1 : ℕ) : ℝ) - (k0 : ℝ) = ((x + 1 : ℕ) : ℝ) := by
        have : k0 + x + 1 - k0 = x + 1 := by omega
        rw [← Nat.cast_sub (by omega), this]
      rw [h_eq, abs_of_nonneg (Nat.cast_nonneg (x + 1))]
    rw [Finset.prod_congr rfl h_term]
    exact prod_range_succ_cast_eq_factorial (r - k0)
  rw [h_left, h_right]

lemma prod_erase_eq_prod_succAbove (r : ℕ) (k : Fin (r + 1)) (f : Fin (r + 1) → ℝ) :
    ∏ j ∈ Finset.univ.erase k, f j = ∏ i : Fin r, f (k.succAbove i) := by
  have h : (Finset.univ : Finset (Fin (r + 1))).erase k = Finset.map k.succAboveEmb Finset.univ := by
    rw [Fin.univ_succAbove r k, Finset.erase_cons]
  rw [h, Finset.prod_map]
  rfl

/- Proof sketch. `∏ j ∈ univ.erase k, |j - k| = k ! * (r - k) !` (split `univ.erase k` into
`j < k` and `j > k`, reindex each by its distance: `Fin.prod_univ_eq_prod_range`,
`Finset.prod_range_add_one_eq_factorial`), so the left side is
`δ⁻¹ ^ r / (k ! * (r - k) !) = δ⁻¹ ^ r * (r.choose k) / r !` (`Nat.choose_mul_factorial_mul_factorial`),
and `r.choose k ≤ 2 ^ r` (`Nat.choose_le_two_pow` or `Nat.sum_range_choose`). -/
/-- The reciprocal distances to one index, scaled by `δ > 0`, multiply to at most
`(2 / δ) ^ r / r !`. -/
theorem prod_erase_inv_distance_le (r : ℕ) (k : Fin (r + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∏ j ∈ Finset.univ.erase k, (δ * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)⁻¹ ≤
      (2 / δ) ^ r / (r.factorial : ℝ) := by
  have hcard : (Finset.univ.erase k).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.succ_sub_one]
  have h_prod_delta : ∏ j ∈ Finset.univ.erase k, δ⁻¹ = (δ⁻¹)^r := by
    rw [Finset.prod_const, hcard]
  have h_split : ∏ j ∈ Finset.univ.erase k, (δ * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)⁻¹ =
      (δ⁻¹)^r * (∏ j ∈ Finset.univ.erase k, |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)⁻¹ := by
    have : ∀ j ∈ Finset.univ.erase k, (δ * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)⁻¹ =
        δ⁻¹ * (|((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)⁻¹ := by
      intro j _
      rw [mul_inv]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, h_prod_delta, Finset.prod_inv_distrib]
  rw [h_split]
  have h_prod_dist : ∏ j ∈ Finset.univ.erase k, |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| =
      (k.val.factorial : ℝ) * ((r - k.val).factorial : ℝ) := by
    rw [prod_erase_eq_prod_succAbove, prod_dist_eq_factorial_mul_factorial]
  rw [h_prod_dist]
  have hk_le : k.val ≤ r := Nat.le_of_lt_succ k.isLt
  have h_choose_nat : r.choose k.val * (k.val.factorial * (r - k.val).factorial) = r.factorial := by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk_le]
  have h_choose_real : (r.choose k.val : ℝ) * ((k.val.factorial : ℝ) * ((r - k.val).factorial : ℝ)) =
      (r.factorial : ℝ) := by
    exact_mod_cast h_choose_nat
  have hB_ne : (k.val.factorial : ℝ) * ((r - k.val).factorial : ℝ) ≠ 0 := by positivity
  have hC_ne : (r.factorial : ℝ) ≠ 0 := by positivity
  have h_inv_eq : ((k.val.factorial : ℝ) * ((r - k.val).factorial : ℝ))⁻¹ =
      (r.choose k.val : ℝ) / (r.factorial : ℝ) := by
    rw [inv_eq_one_div, div_eq_iff hB_ne, mul_comm, ← mul_div_assoc,
      mul_comm ((k.val.factorial : ℝ) * ((r - k.val).factorial : ℝ)),
      h_choose_real, div_self hC_ne]
  rw [h_inv_eq]
  have h_choose_le : (r.choose k.val : ℝ) ≤ (2 ^ r : ℝ) := by
    have h_nat : r.choose k.val ≤ 2 ^ r := by
      have h_sum : ∑ m ∈ Finset.range (r + 1), r.choose m = 2 ^ r := Nat.sum_range_choose r
      have hk_mem : k.val ∈ Finset.range (r + 1) := Finset.mem_range.mpr k.isLt
      have h_le := Finset.single_le_sum (f := fun m ↦ r.choose m) (fun _ _ ↦ Nat.zero_le _) hk_mem
      rwa [h_sum] at h_le
    exact_mod_cast h_nat
  have h_pow_nonneg : 0 ≤ (δ⁻¹)^r := by positivity
  have hC_pos : 0 < (r.factorial : ℝ) := by positivity
  have h_mul_le : (δ⁻¹)^r * (r.choose k.val : ℝ) ≤ (δ⁻¹)^r * (2 ^ r : ℝ) :=
    mul_le_mul_of_nonneg_left h_choose_le h_pow_nonneg
  have h_div_le : ((δ⁻¹)^r * (r.choose k.val : ℝ)) / (r.factorial : ℝ) ≤
      ((δ⁻¹)^r * (2 ^ r : ℝ)) / (r.factorial : ℝ) :=
    div_le_div_of_nonneg_right h_mul_le (le_of_lt hC_pos)
  have h_left_eq : (δ⁻¹)^r * ((r.choose k.val : ℝ) / (r.factorial : ℝ)) =
      ((δ⁻¹)^r * (r.choose k.val : ℝ)) / (r.factorial : ℝ) := by
    ring
  rw [h_left_eq]
  refine le_trans h_div_le ?_
  have h_num : (δ⁻¹)^r * (2 ^ r : ℝ) = (2 / δ) ^ r := by
    rw [← mul_pow, mul_comm, div_eq_mul_inv]
  rw [h_num]

end Hilbert16.MixedLayers
