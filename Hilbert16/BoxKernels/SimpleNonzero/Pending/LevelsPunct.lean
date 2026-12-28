import Hilbert16.BoxKernels.SimpleNonzero.Levels
/-!
# Punctured neighbourhoods and equally spaced levels

Every positive number has a punctured neighbourhood covered by the value sets
between consecutive levels and the ray above the last level.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Set

/- Proof sketch. Three cases.
(A) K c < y: r := y - K c; then (y - r, y + r) ⊆ (K c, ∞) = levelSets c K (Fin.last K).
(B) y ≤ K c and y ≠ k c for every 1 ≤ k ≤ K: with k := ⌊y / c⌋₊ (`Nat.floor_le`,
`Nat.lt_floor_add_one`) we get k c < y < (k + 1) c and k < K; r := min (y - k c) ((k + 1) c - y);
then (y - r, y + r) ⊆ (k c, (k + 1) c) = levelSets c K ⟨k, _⟩.
(C) y = k c with 1 ≤ k ≤ K: r := c; for y' < y take index k - 1 (interval ((k-1) c, k c));
for y' > y take index k when k < K (interval (k c, (k+1) c)) and Fin.last K when k = K (ray).
Membership: unfold `levelSets`, `simp` the `if` with the index bound, then `abs_lt` and linarith. -/
lemma levelSets_punct_of_gt_mul (c : ℝ) (K : ℕ) (y : ℝ) (hy : (K : ℝ) * c < y) :
    ∃ r > 0, ∀ y', |y' - y| < r → y' ≠ y → ∃ l : Fin (K + 1), y' ∈ levelSets c K l := by
  refine ⟨y - (K : ℝ) * c, sub_pos.mpr hy, fun y' hy' _ => ⟨Fin.last K, ?_⟩⟩
  unfold levelSets
  split_ifs with h_lt
  · exfalso; revert h_lt; simp
  · rw [mem_Ioi]
    have : - (y - (K : ℝ) * c) < y' - y := (abs_lt.mp hy').1
    linarith

lemma levelSets_punct_of_between (c : ℝ) (K : ℕ) (k : ℕ) (hk : k < K)
    (y : ℝ) (h1 : (k : ℝ) * c < y) (h2 : y < ((k : ℝ) + 1) * c) :
    ∃ r > 0, ∀ y', |y' - y| < r → y' ≠ y → ∃ l : Fin (K + 1), y' ∈ levelSets c K l := by
  have hr_pos : 0 < min (y - (k : ℝ) * c) (((k : ℝ) + 1) * c - y) :=
    lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  refine ⟨min (y - (k : ℝ) * c) (((k : ℝ) + 1) * c - y), hr_pos, fun y' hy' _ => ?_⟩
  refine ⟨⟨k, Nat.lt_succ_of_lt hk⟩, ?_⟩
  unfold levelSets
  split_ifs with h_lt
  · rw [mem_Ioo]
    have h_abs := abs_lt.mp hy'
    have hr1 : min (y - (k : ℝ) * c) (((k : ℝ) + 1) * c - y) ≤ y - (k : ℝ) * c := min_le_left _ _
    have hr2 : min (y - (k : ℝ) * c) (((k : ℝ) + 1) * c - y) ≤ ((k : ℝ) + 1) * c - y := min_le_right _ _
    constructor
    · linarith
    · linarith
  · dsimp at h_lt
    exact (h_lt hk).elim

lemma levelSets_punct_of_eq_mul {c : ℝ} (hc : 0 < c) (K : ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ K)
    (y : ℝ) (hy : y = (k : ℝ) * c) :
    ∃ r > 0, ∀ y', |y' - y| < r → y' ≠ y → ∃ l : Fin (K + 1), y' ∈ levelSets c K l := by
  refine ⟨c, hc, fun y' hy' hne => ?_⟩
  have h_abs := abs_lt.mp hy'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk_pred : k - 1 < K + 1 := by omega
    refine ⟨⟨k - 1, hk_pred⟩, ?_⟩
    unfold levelSets
    split_ifs with h_lt
    · rw [mem_Ioo]
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      have hk_add : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [hk_sub]; ring
      constructor
      · rw [hk_sub]
        have : ((k : ℝ) - 1) * c = (k : ℝ) * c - c := by ring
        rw [this, ← hy]
        linarith
      · rw [hk_add, ← hy]
        linarith
    · dsimp at h_lt
      omega
  · by_cases hk_lt : k < K
    · refine ⟨⟨k, by omega⟩, ?_⟩
      unfold levelSets
      split_ifs with h_lt
      · rw [mem_Ioo]
        have : ((k : ℝ) + 1) * c = (k : ℝ) * c + c := by ring
        constructor
        · linarith
        · rw [this, ← hy]
          linarith
      · dsimp at h_lt
        exact (h_lt hk_lt).elim
    · have hk_eq : k = K := by omega
      refine ⟨Fin.last K, ?_⟩
      unfold levelSets
      split_ifs with h_lt
      · exfalso; revert h_lt; simp
      · rw [mem_Ioi]
        subst hy hk_eq
        linarith

/-- Every positive number has a punctured neighbourhood covered by the
level sets. -/
theorem levelSets_punct {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∀ y : ℝ, 0 < y → ∃ r > 0, ∀ y', |y' - y| < r → y' ≠ y →
      ∃ l : Fin (K + 1), y' ∈ levelSets c K l := by
  intro y hy
  by_cases h_gt : (K : ℝ) * c < y
  · exact levelSets_punct_of_gt_mul c K y h_gt
  · have h_le : y ≤ (K : ℝ) * c := not_lt.mp h_gt
    set k := ⌊y / c⌋₊
    have h_c_nonneg : 0 ≤ y / c := div_nonneg hy.le hc.le
    have hk_le : (k : ℝ) ≤ y / c := Nat.floor_le h_c_nonneg
    have h_mul_le : (k : ℝ) * c ≤ y := (le_div_iff₀ hc).mp hk_le
    have h_lt_mul : y < ((k : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (y / c))
    by_cases hy_eq : y = (k : ℝ) * c
    · have hk_pos : 1 ≤ k := by
        by_contra h_zero
        have hk0 : k = 0 := by omega
        have hk_zero_r : (k : ℝ) = 0 := by exact_mod_cast hk0
        have : y = 0 := by
          calc y = (k : ℝ) * c := hy_eq
          _ = 0 * c := by rw [hk_zero_r]
          _ = 0 := zero_mul c
        linarith
      have hk_le_K : k ≤ K := by
        by_contra h_not
        have : (K : ℝ) + 1 ≤ (k : ℝ) := by
          have h_le : K + 1 ≤ k := by omega
          exact_mod_cast h_le
        have : ((K : ℝ) + 1) * c ≤ (k : ℝ) * c := by nlinarith
        linarith
      exact levelSets_punct_of_eq_mul hc K k hk_pos hk_le_K y hy_eq
    · have hk_lt_y : (k : ℝ) * c < y := lt_of_le_of_ne h_mul_le (Ne.symm hy_eq)
      have hk_lt_K : k < K := by
        by_contra h_not
        have : (K : ℝ) ≤ (k : ℝ) := by
          have h_le : K ≤ k := by omega
          exact_mod_cast h_le
        have : (K : ℝ) * c ≤ (k : ℝ) * c := by nlinarith
        linarith
      exact levelSets_punct_of_between c K k hk_lt_K y hk_lt_y h_lt_mul

end Hilbert16.BoxKernels
